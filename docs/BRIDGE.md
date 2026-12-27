# The frozen statement and the bridge

`audit/ROOT.lean` is a second statement of the theorem. It imports only Mathlib and uses its own definitions (namespace `FixedHopping`). It was written and frozen while the formal proof was still being built, so that the target could not drift. Its sha256 is

    420577acc032613b2ac4aac581f87af590e2017ae346d283860b2add7b22bb9b

Check with `shasum -a 256 audit/ROOT.lean`. The file is kept byte for byte. Its header therefore still contains the word "Private", which described its status at that time, and it says that it contains no proof.

| Step | Declaration | File |
|---|---|---|
| The two Hamiltonians and pair operators are the same matrices | `Bridge.ham_eq`, `Bridge.pair_eq` | `audit/BrTorus.lean` |
| The frozen ground average is the average over a ground basis | `Bridge.fill_eq`, `Bridge.rho_eq` | `audit/BrGround.lean` |
| The two definitions of the special value agree | `Bridge.root_iff` | `audit/BrRoot.lean` |
| **The frozen statement holds** | `Bridge.ROOT_holds` | `audit/BrRoot.lean` |

`Bridge.ROOT_holds` has no hypotheses and is covered by the axiom report.

## The disconnected-plaquettes control
`audit/Disconnected.lean` removes the links (`κ = 0` in `Audit.Claim`; `κ = 1` is the theorem, `Audit.claim_one`). Then the pair correlation between different plaquettes is exactly 0 (`Audit.corr_zero`), the total is at most `64 L²` (`Audit.intensity_le`), and both bounds of the theorem are false for every `r` and `ε` (`Audit.disconnected_false_each`). The order property in the frozen file (`FixedHopping.PairOrder r 0`) also fails without links, for every `r` (`Audit.root_disconnected` in `audit/Trivial.lean`). So the theorem is not true merely because of how pair order is defined. `Audit.large_false` shows that the bound cannot be raised above 64.
