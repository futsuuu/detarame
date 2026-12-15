{
  description = "detarame: a Lean kernel checker written in Zig";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  };

  outputs =
    { self, nixpkgs }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in
    {
      packages = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.stdenv.mkDerivation {
            pname = "detarame";
            version = "0.1.0";
            src = self;

            nativeBuildInputs = [ pkgs.zig ];

            buildPhase = ''
              runHook preBuild
              export HOME="$TMPDIR"
              export ZIG_GLOBAL_CACHE_DIR="$TMPDIR/zig-global-cache"
              zig build -Doptimize=ReleaseFast --prefix "$out"
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              runHook postInstall
            '';

            meta = {
              description = "Lean kernel checker written in Zig";
              homepage = "https://github.com/futsuuu/detarame";
              license = pkgs.lib.licenses.mit;
              mainProgram = "detarame";
            };
          };
        }
      );

      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.mkShell {
            packages = [
              pkgs.zig
              pkgs.python3
            ];
          };
        }
      );
    };
}
