# Meno

Read `README.md` first for the overview, headline results, scope of the
physical vocabulary, and build commands. Topic guides live in `docs/`.

Ground rules:

- Zero `sorry`, zero `axiom` declarations; `nix develop -c nu tasks.nu check`
  (`nix flake check` plus `lake build --wfail`) must stay green.
- The root module `Meno.lean` is the compiled module index; keep new modules
  listed there in logical order.

## Documentation

In the development shell, edit marked findings in `docs/Blueprint.lean`
and run `math-blueprint --update`. Run `math-docs update` to refresh
Lean links, comparator configuration, and finding locations. After
building the library, `math-docs check --built` checks links against Lean
and `math-verify` checks the headline proofs.
