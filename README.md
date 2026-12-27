# Ground-state pair order in an array of weakly linked Hubbard plaquettes: Lean 4 proof

**Main theorem:** `FH.Main.final` in `FH/Final.lean`. No hypotheses; axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Read these first.** The statement depends on two short files only: `FH/A_Fock.lean` (fermions on a finite set of modes) and `FH/A_Model.lean` (Hamiltonian, filling, ground space, pair operator, `IsRoot`, `Theorem_0_1`). A second statement, written separately and frozen before the formal proof was complete, is `audit/ROOT.lean`. `Bridge.ROOT_holds` in `audit/BrRoot.lean` derives it from `FH.Main.final`.

## What is proved
For the two-dimensional array of four-site Hubbard plaquettes defined there, at one special value `r_*` of a parameter of the link: there is a threshold `ε_* > 0` such that for every fixed hopping `0 < ε < ε_*` the average over the whole ground space has pair order at least 0.21 (the squared total pair operator, divided by the square of the number of plaquettes), and pair correlation at least 0.09 at every displacement, in the limit of large even `L`.

## What is not proved
See `docs/SCOPE.md`. In short: no value of `ε_*`; even `L` only; exactly `3L²/2` electrons of each spin; an average over the ground space, not a statement about each ground state; one special real link, not the ordinary square-lattice Hubbard model; nothing about positive temperature, gaps, uniqueness or superfluid response.

## Build
Needs `git`, about 12 GB of disk and 16 GB of memory. The toolchain is pinned in `lean-toolchain` (Lean 4.24.0), Mathlib and its dependencies by commit in `lake-manifest.json`.
```
git clone https://github.com/OisinMoriarty/plaquette-pair-order && cd plaquette-pair-order
# with elan installed (https://github.com/leanprover/elan)
lake exe cache get     # compiled Mathlib
lake build             # all modules FH.* and audit/; fails if any axiom beyond the three is used
scripts/replay.sh 4    # optional: every constant through the kernel once more
```
The build took about one hour on a computer with 10 cores and 16 GB of memory. The optional replay also needs `python3`.

Do not run `lake update`: it would change the pinned versions. `lake build` prints many `#print axioms` lines; they are informative only. The last module, `audit/AxiomReport.lean`, prints the report for the whole project. A copy of its output is in `docs/AXIOMS.txt`.

## Layout
| Path | Content |
|---|---|
| `FH/` | the proof: 4,627 modules, of which 96 are copies of Mathlib files (`THIRD_PARTY.md`) |
| `audit/ROOT.lean` | the frozen statement (sha256 `420577acc032613b2ac4aac581f87af590e2017ae346d283860b2add7b22bb9b`) |
| `audit/BrTorus.lean`, `BrGround.lean`, `BrRoot.lean` | the bridge from `FH.Main.final` to the frozen statement |
| `audit/Disconnected.lean` | control: with the links removed the same claim is FALSE (`Audit.disconnected_false`; each bound separately, for all parameters: `Audit.disconnected_false_each`) |
| `audit/Trivial.lean` | the hypotheses can be met at arbitrarily large sizes (`Audit.not_vacuous`); an empty basis does not help |
| `audit/AxiomReport.lean` | axiom report |
| `scripts/` | kernel replay |
| `docs/` | scope, map from the paper to Lean, flagged sentences, bridge and control, modelling choices, axiom report, how the text was checked, references, contributions |
| `paper/` | the paper (`main.pdf`), the supplement (`supplement.pdf`), and both in one file (`combined.pdf`); sources for pdfLaTeX |

## Reading the sources
Names such as `H_13` or `FH.K9.c3` follow the numbering of the supplement where possible; other prefixes are only file groups. Comments were written while the proof was under construction. **INPUT** and "conditional" in a comment mean that the proposition is a named hypothesis of that file. `FH.Main.final` has no hypotheses, so every proposition it depends on is proved in some module. Some modules keep earlier encodings, a few of them with proofs that they are false (for example `V_No`); these are not used by the final theorem. "Line n" in comments refers to a working text that is not part of this repository.

## Licence
- Lean code and scripts (`FH/`, `audit/`, `scripts/`): Apache License 2.0, see `LICENSE`. The files copied from Mathlib and Lean are listed in `THIRD_PARTY.md`; they are under the same licence and keep their copyright notices.
- Paper and documents (`paper/`, `docs/`, `README.md`): Creative Commons Attribution 4.0 International (CC BY 4.0), see `paper/LICENSE`.

## Citation
See `CITATION.cff`.
