{
  description = "qbe-rs — Pure-Rust port of the QBE compiler backend";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    crane.url = "github:ipetkov/crane";
  };

  outputs =
    {
      nixpkgs,
      rust-overlay,
      crane,
      ...
    }:
    let
      # Explicit 3-system exception (DEC-02 / A-F3): Nixpkgs 26.11 dropped x86_64-darwin.
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];

      forAllSystems = nixpkgs.lib.genAttrs systems;

      perSystem = forAllSystems (
        system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ (import rust-overlay) ];
          };

          rustToolchain = pkgs.rust-bin.stable.latest.default.override {
            extensions = [
              "rustfmt"
              "clippy"
              "rust-src"
              "rust-analyzer"
            ];
          };

          craneLib = (crane.mkLib pkgs).overrideToolchain rustToolchain;

          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter =
              path: type:
              (craneLib.filterCargoSources path type)
              || (pkgs.lib.hasInfix "/tests/" path)
              || (pkgs.lib.hasInfix "/docs/src/" path);
          };

          linuxCrossTools = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux (
            [ pkgs.qemu-user ]
            ++ pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isx86_64) [
              pkgs.pkgsCross.gnu64.stdenv.cc
            ]
            ++ pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isAarch64) [
              pkgs.pkgsCross.aarch64-multiplatform.stdenv.cc
            ]
            ++ pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isRiscV64) [
              pkgs.pkgsCross.riscv64.stdenv.cc
            ]
          );

          commonArgs = {
            inherit src;
            pname = "qbe-rs";
            version = "0.1.0";
            strictDeps = true;
          };

          cargoArtifacts = craneLib.buildDepsOnly commonArgs;

          qbe-rs = craneLib.buildPackage (
            commonArgs
            // {
              inherit cargoArtifacts;
              doCheck = false;
            }
          );

          typstFontPaths = "${pkgs.libertinus}:${pkgs.ubuntu-classic}";
        in
        {
          packages = {
            inherit qbe-rs;
            default = qbe-rs;
          };

          apps = {
            default = {
              type = "app";
              program = "${qbe-rs}/bin/qbe";
            };
          };

          checks = {
            clippy = craneLib.cargoClippy (
              commonArgs
              // {
                inherit cargoArtifacts;
                cargoClippyExtraArgs = "--workspace --all-targets -- -D warnings";
              }
            );

            fmt = craneLib.cargoFmt {
              inherit src;
              pname = "qbe-rs";
              version = "0.1.0";
            };

            unit-and-native = craneLib.cargoTest (
              commonArgs
              // {
                inherit cargoArtifacts;
                nativeBuildInputs = [
                  pkgs.llvmPackages.clang-unwrapped
                ]
                ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.gcc ];
                QBE_CLANG = "${pkgs.llvmPackages.clang-unwrapped}/bin/clang";
                cargoTestExtraArgs = "-- --skip cross_amd64_ --skip cross_rv64_ --skip cross_arm64_ --skip drop_in_upstream_ --skip bench_arm64_asm_instruction_count_parity";
              }
            );

            docs-pdf = pkgs.runCommand "qbe-rs-docs-pdf" { } ''
              mkdir -p "$out"
              TYPST_FONT_PATHS="${typstFontPaths}" \
                ${pkgs.typst}/bin/typst compile --ignore-system-fonts \
                ${src}/docs/src/qbe-rs-architecture.typ "$out/qbe-rs-architecture.pdf"
            '';
          }
          // pkgs.lib.optionalAttrs
            (pkgs.stdenv.hostPlatform.isLinux && !pkgs.stdenv.hostPlatform.isx86_64)
            {
              cross-amd64 = craneLib.cargoTest (
                commonArgs
                // {
                  inherit cargoArtifacts;
                  QBE_CROSS_AMD64_CC = "${pkgs.pkgsCross.gnu64.stdenv.cc}/bin/x86_64-unknown-linux-gnu-gcc";
                  QBE_QEMU_X86_64 = "${pkgs.qemu-user}/bin/qemu-x86_64";
                  cargoTestExtraArgs = "-p qbe-cli --test cross_qemu -- cross_amd64_sysv_59_of_59";
                }
              );
            }
          // pkgs.lib.optionalAttrs
            (pkgs.stdenv.hostPlatform.isLinux && !pkgs.stdenv.hostPlatform.isRiscV64)
            {
              cross-rv64 = craneLib.cargoTest (
                commonArgs
                // {
                  inherit cargoArtifacts;
                  QBE_CROSS_RV64_CC = "${pkgs.pkgsCross.riscv64.stdenv.cc}/bin/riscv64-unknown-linux-gnu-gcc";
                  QBE_QEMU_RV64 = "${pkgs.qemu-user}/bin/qemu-riscv64";
                  QBE_QEMU_RISCV64 = "${pkgs.qemu-user}/bin/qemu-riscv64";
                  cargoTestExtraArgs = "-p qbe-cli --test cross_qemu -- cross_rv64_58_of_58_plus_3_lp64d_boundary";
                }
              );
            }
          // pkgs.lib.optionalAttrs
            (pkgs.stdenv.hostPlatform.isLinux && !pkgs.stdenv.hostPlatform.isAarch64)
            {
              cross-arm64 = craneLib.cargoTest (
                commonArgs
                // {
                  inherit cargoArtifacts;
                  QBE_CROSS_ARM64_CC = "${pkgs.pkgsCross.aarch64-multiplatform.stdenv.cc}/bin/aarch64-unknown-linux-gnu-gcc";
                  QBE_QEMU_AARCH64 = "${pkgs.qemu-user}/bin/qemu-aarch64";
                  cargoTestExtraArgs = "-p qbe-cli --test cross_qemu -- cross_arm64_58_of_58";
                }
              );
            };

          devShells = {
            default = craneLib.devShell {
              packages = [
                pkgs.jujutsu
                pkgs.typst
                pkgs.libertinus
                pkgs.ubuntu-classic
                pkgs.llvmPackages.clang-unwrapped
              ]
              ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.gcc ]
              ++ linuxCrossTools;
              QBE_CLANG = "${pkgs.llvmPackages.clang-unwrapped}/bin/clang";
              TYPST_FONT_PATHS = typstFontPaths;
            };
          };
        }
      );
    in
    {
      packages = forAllSystems (system: perSystem.${system}.packages);
      apps = forAllSystems (system: perSystem.${system}.apps);
      checks = forAllSystems (system: perSystem.${system}.checks);
      devShells = forAllSystems (system: perSystem.${system}.devShells);
    };
}
