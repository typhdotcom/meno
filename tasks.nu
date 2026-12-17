# Sources read at a fixed commit of their repo.
const deps = [
    [name repo rev];
    [droste ~/dev/droste 1be72cae66efbb3bbffa9d0af7c9b9e741d7ef48]
]

def main [] {
    print "usage: nu tasks.nu <task>"
    print ""
    print "tasks:"
    print "  axioms   audit headline axioms under --trust=0"
    print "  check    run flake checks, build Lean with warnings as errors, and audit axioms"
    print "  fmt      rewrite the tree with the flake's formatters"
    print "  deps     install the pinned droste source"
    print "  snapshot export meno to the global math store"
    print "  project NAME get or compute a stored droste projector run"
}

# Audit headline axioms against comparator/config.json under --trust=0
def "main axioms" [] {
    math-docs axioms
}

# Check the flake, reject Lean warnings, and audit headline axioms.
def "main check" [] {
    nix flake check
    lake build --wfail
    main axioms
}

# Rewrite the tree with the flake's formatters
def "main fmt" [] {
    nix fmt
}

# Write each pinned source tree into deps/<name>, without touching its repo
def "main deps" [] {
    for d in $deps {
        let repo = $d.repo | path expand
        let dest = $env.FILE_PWD | path join deps $d.name
        let stamp = $dest | path join .rev
        if ($stamp | path exists) and (open $stamp | str trim) == $d.rev { continue }
        if ($dest | path exists) { rm -r $dest }
        let files = ^jj --ignore-working-copy -R $repo file list -r $d.rev | lines
        for f in $files {
            let out = $dest | path join $f
            mkdir ($out | path dirname)
            ^jj --ignore-working-copy -R $repo file show -r $d.rev $f | save --raw $out
        }
        $d.rev | save $stamp
        print --stderr $"($d.name): ($files | length) files at ($d.rev)"
    }
}

# Install droste before loading the module used by store operations.
def store [args: list<string>] {
    main deps
    let root = $env.FILE_PWD
    let result = ^nix develop $root -c nu ($root | path join scripts store.nu) ...$args
        | tee --stderr { lines | each {|line| print --stderr $line } } | complete
    if $result.exit_code != 0 { error make {msg: "Store command failed."} }
    # Perkeep's claim receipts precede the final snapshot or run reference.
    $result.stdout | lines | last
}

def "main snapshot" [] { store [snapshot] }
def "main project" [name: string] { store [project $name] }
