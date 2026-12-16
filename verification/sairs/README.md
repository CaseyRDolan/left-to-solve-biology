# SAIRS Conjecture 15 in Lean

This is the verification package for [Left to Solve Biology #769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769), concerning [Ottaviano, Sensi and Sottile, Conjecture 15](https://arxiv.org/abs/2109.05122). CaseyRDolan contributed the argument with OpenAI Codex. The manuscript and its acknowledgments are in [the original submission](https://github.com/CaseyRDolan/left-to-solve-biology/blob/1efa1565e456e3a46acaa45a69c5775b4a42f63f/evidence/sairs-global-stability-conjecture/CaseyRDolan-1/README.md).

**Start with [SAIRSExtended.lean](SAIRSExtended.lean).** The last theorem, `SAIRS.global_result`, states the assumptions in terms of the eight original rates. It imports only Mathlib modules. All three proof files are free of placeholders. The two versions under `pr989` and `pr1133` use the same proof and each ends with a short derivation of the corresponding contributor's precise statement. Use one version at a time because the proposals give different meanings to the same Lean names.

## Result

All rates are constant and nonnegative. Assume α > 0, δI + μ > 0 and R₀ > 1. The threshold forces γ + μ > 0 and at least one positive transmission rate. No inequality between βA and δI is needed.

On the unit simplex take A + I > 0, with A > 0 required if βI = 0. The endemic point is unique, Lyapunov stable and attracts every such forward solution. The proof derives existence, uniqueness and invariance from the four equations. A strictly positive initial state stays strictly positive at every finite time. The limiting R coordinate is positive exactly when δA + δI + ν > 0. A separate theorem, `SAIRS.Params.continuation`, extends a given finite solution.

| Local check | Source | Outcome |
|---|---|---|
| Lean 4.33.1 with warnings treated as errors | [Standalone source](SAIRSExtended.lean) | [Passed with only the standard axioms](logs/compile.log) |
| Kernel replay of the compiled module | `leanchecker -v SAIRSExtended` | [Passed](logs/replay.log) |
| [#989](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989), proposed by bigdog69-lab | [Exact-type proof](pr989/proofs/sairs-global-stability-conjecture.lean) | [Guard accepted](logs/pr989.json) |
| [#1133](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133), proposed by 0thomas | [Exact-type proof](pr1133/proofs/sairs-global-stability-conjecture.lean) | [Guard accepted](logs/pr1133.json) |

The two statements are [#989 at 98695446](https://github.com/bigdog69-lab/left-to-solve-biology/blob/98695446a83fcab938f7ad44e3b3d8e2ad071d38/Statements/sairs-global-stability-conjecture.lean) and [#1133 at 5699695a](https://github.com/0thomas/left-to-solve-biology/blob/5699695aa316ad98d177f0def69e4b07cf7e3a9f/Statements/sairs-global-stability-conjecture.lean). The first assumes μ > 0 and allows the endemic R coordinate to vanish. The second includes μ = 0, requires a positive total inflow coefficient for R and asks for uniqueness of forward solutions. Both credit #769. The checks used their unmodified statement files and the proof developed here.

Each proposed statement has the repository's required placeholder for the theorem to be proved. The checker compares the proof with its exact type and audits dependencies. The proof depends only on `propext`, `Classical.choice` and `Quot.sound`. Neither proof uses the placeholder as a premise. These are local results. Maintainers still need to review the translation and select a statement. The certified numerical submission in #769 remains limited to the two-box volume.

## Replay the standalone theorem

Use a fresh checkout. The following commands assume Bash, Git, Lean via elan, Python 3 and the Mathlib cache. Start in this package directory. The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The local run used those dependencies from an offline cache, with Lake paths directed to the cache.

```bash
set -eu
sha256sum -c SHA256SUMS
pkg="$PWD"
work=$(mktemp -d)
git clone https://github.com/lefttosolve-bio/left-to-solve-biology.git "$work/bio"
cd "$work/bio"
git checkout --detach 40df138ebc9826807c54e5fa3d291dab0bddc7f5
lake exe cache get
cp "$pkg/SAIRSExtended.lean" .
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SAIRSExtended.olean SAIRSExtended.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v SAIRSExtended'
```

## Check one exact statement

Continue in the fresh checkout above. Set `pr=989` or `pr=1133`. Each invocation uses a matching pinned statement and the corresponding proof. Use a fresh checkout per proposal. The script verifies the statement and guard hashes before it compiles anything. The original statement files remain in the authors' repositories.

```bash
pr=989
bash "$pkg/check-proposal.sh" "$pr"
```

The guard must report `accepted` for the **proof**. A successful statement check alone only establishes that its declaration compiles.
