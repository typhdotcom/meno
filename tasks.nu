def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  axioms   audit headline axioms under --trust=0"
    print "  check    run flake checks, build Lean with warnings as errors, and audit axioms"
    print "  fmt      rewrite the tree with the flake's formatters"
}

# Audit headline axioms against comparator/config.json under --trust=0
def "main axioms" [] {
    math-docs axioms
}

# Check the flake, reject Lean warnings, and audit headline axioms.
def "main check" [] {
    nix flake check
    lake build Meno comparator.Solution --wfail
    lake build comparator.Challenge
    main axioms
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}
