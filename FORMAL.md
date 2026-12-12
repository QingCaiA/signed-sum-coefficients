# Checking the Lean proofs

[Statement map](CLAIMS.md) · [Project imports](Signed.lean) · [Exact statements and axioms](verification/axioms.txt) · [Replay report](verification/run.txt) · [Build log](verification/build.txt)

The Lean library proves the three coefficient questions and the further binary precision results in the [research note](proof.pdf). It uses Lean 4.19.0 and [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The exact toolchain and package revisions are committed in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

## Reproduction from a fresh clone

Use Git, Lean's elan toolchain manager and Python 3.10 or later. The wrapper uses the Python standard library. The first run requires access to the pinned Lean toolchain, Git dependencies and the Mathlib binary cache.

```sh
git clone https://github.com/QingCaiA/signed-sum-coefficients.git
cd signed-sum-coefficients
python verify_lean.py --fetch
```

The optional `--fetch` asks the Mathlib cache executable for the imported modules. When the dependencies are already present, `python verify_lean.py` is sufficient. To keep a new set of logs in a previously nonexistent directory, run `python verify_lean.py --record local-report`. Lake writes build products in `.lake/`. No compiled proof objects are tracked.

To run the checks directly with the dependencies installed, use the following commands from the repository root.

```sh
lake build Signed
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The published run used a clean project build directory and a local copy of the external toolchain and package caches. [Source hashes](verification/source.sha256) cover the proof files, audit tools and configuration. From a Unix shell, `sha256sum -c verification/source.sha256` verifies these inputs. Versions, paths in the Lean version banner and Lake progress messages may differ across platforms.

## What each check establishes

1. **Elaboration and kernel checking.** Lake builds every module imported by `Signed.lean`. The wrapper checks that this list matches the source directory. Warnings are errors for the library. The proof modules use mathematical definitions over exact rationals, natural numbers, integer valuations and polynomial rings.
2. **Statement inspection.** [Audit.lean](Audit.lean) runs `#check` and `#print axioms` for 115 named results. The printed statements expose the assumptions and quantifiers, including arbitrary powers, support constraints, the minimal summation limit, all pivots and the precision parameter. The wrapper checks the reported axiom lists.
3. **Kernel replay.** [Replay.lean](Replay.lean) reads the project module data and constructs a fresh environment containing only the external imports. It rejects local axioms, partial and unsafe declarations, and name collisions with the base environment. When modules independently generate the same equation theorem, the checker requires identical statements and checks each proof under a separate name. Lean's `Environment.replay` resubmits the declarations to the kernel. Each resulting name must be present.
4. **Transitive audit.** The replay script uses Lean's axiom collector on every project declaration, including private proofs and generated lemmas. Only `propext` (propositional extensionality), `Classical.choice` and `Quot.sound` are allowed. No unchecked proof placeholder, native decision oracle or added axiom is used. The `noncomputable` modifier on definitions suppresses generation of executable code. Their full defining terms remain kernel checked.

The number of theorem entries in the replay report includes generated equation lemmas and internal proofs. It is not a count of original discoveries. The trust base includes Lean's kernel and the pinned external library environment. Replay uses the Lean kernel a second time, without an independent implementation of that kernel.

## How to inspect the proofs

- Start with [Original.lean](Signed/Original.lean) for the literal last-coordinate sign convention. The identity `original_eq` lets every result about `Q` apply to that orientation.
- For the terminating series, read [MainFour.lean](Signed/MainFour.lean) and [Sparse.lean](Signed/Sparse.lean). The algebraic proof uses weighted adjacent coefficients and a telescoping sum. The Rodrigues and orthogonality lemmas are also proved, with the integral defined on rational polynomials by antiderivatives.
- For the five-entry question, [Five.lean](Signed/Five.lean) extracts the coefficient of two substituted four-variable products. The named results also prove the symmetry of the pair kernel and the average over ten distinct pairs.
- For arbitrary dimension, [General.lean](Signed/General.lean) proves the multiplicity formula using Euler identities on finite coefficient boxes. [Consequences.lean](Signed/Consequences.lean) carries it back to the signed product, proves pivot independence and gives the normalized truncation theorem.

The numerical verifier `verify.py` tests the separate coefficient calculator. Neither is an input to a mathematical proof. Historical priority, peer review and the behavior of the Python interpreter are outside the formal statements.
