{ inputs, self, ... }:
{
  perSystem =
    { pkgs, system, ... }:
    let
      math = inputs.math.packages.${system};
    in
    {
      checks.docs = pkgs.runCommand "check-meno-docs" { } ''
        ${math.math-docs}/bin/math-docs check ${self}
        touch "$out"
      '';

      devShells.default = pkgs.mkShell {
        # elan manages the Lean toolchain named in lean-toolchain; curl and
        # git are what it reaches for when fetching one.
        packages = [
          math.math-docs
          math.blueprint
          math.verify
          pkgs.bubblewrap
          pkgs.curl
          pkgs.uv
          pkgs.nushell
          inputs.typh-perkeep.packages.${system}.default
          pkgs.elan
          pkgs.git
        ];

        shellHook = ''
          export PERKEEP_STATE="''${XDG_STATE_HOME:-$HOME/.local/state}/perkeep-math"
          export CAMLI_CONFIG_DIR="$PERKEEP_STATE/config"
          export PK_SERVER=http://localhost:3180
          export ELAN_HOME="''${ELAN_HOME:-$HOME/.elan}"
          # Comparator looks up nanoda_bin on PATH. Elan has no proxy for it.
          if [ -f lean-toolchain ] && toolchain=$(lean --print-prefix); then
            export PATH="$PATH:$toolchain/bin"
          fi
        '';
      };
    };
}
