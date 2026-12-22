# Builds the library.
#
#   nix run .#build        # the whole build, writes target/debug/libedbm.rlib
#   nix develop            # a shell for working on it, with cargo
{
  description = "Tools to build EDBM";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs =
    { self, nixpkgs, ... }:
    let
      pkgs = nixpkgs.legacyPackages.x86_64-linux;
    in
    {
      # The whole build, for `nix run .#build` from any directory of the repository.
      # Each step runs in the dev shell below, which has the tools.
      packages.x86_64-linux.build = pkgs.writeShellApplication {
        name = "build";
        text = ''
          develop() { nix --extra-experimental-features "nix-command flakes" develop path:${self} --command "$@"; }
          root=$(git rev-parse --show-toplevel)
          cd "$root"

          # Cargo.lock pins the dependencies. It is committed although .gitignore lists it.
          develop cargo build --locked

          echo "Built $root/target/debug/libedbm.rlib"
        '';
      };

      # mkShell brings the C compiler that rustc links with.
      devShells.x86_64-linux.default = pkgs.mkShell {
        packages = [
          pkgs.cargo
          pkgs.rustc
        ];
      };
    };
}
