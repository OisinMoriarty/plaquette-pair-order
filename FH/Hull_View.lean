/-
Hull: the hypotheses h0, hm of Hull.compare from Clip.NeedShift (proved for the data in FH.TT.need_data).
Tiny and fits follow from the bound of the width.
-/
import FH.Hull_Compare
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Hull
open FH.R6 FH.R6.CN FH.CY.GT Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ} {hor : Bool}

theorem term (hv : s.Valid) (hp : s.Period k d J) (shift : Clip.NeedShift s) {X : Finset Cell}
    (ne : X.Nonempty) (c : (cdiam X:ℝ) ≤ 9*s.R k) {h : History} {ω : HB d J} (cl : PA.cls J ω.1)
    (pin : ¬ (s.g = 0 ∧ pinIn X h))
    (ex : ∃ ν : HB d J, Shw (shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X)) ν)
    (look : Clip.LookAt X h ω) :
    s.Φ k X h [] = classValue (s.S d J hor k).1 ω ∅ 0 (projection d J X) := by
  have r := radius_low hv k
  have hd := hp.hd
  have hJ := hp.hJ
  have a : 4*cdiam X+16 ≤ d := by exact_mod_cast (show (4*cdiam X+16:ℝ) ≤ d by linarith)
  have b : 4*cdiam X+16 ≤ J := by exact_mod_cast (show (4*cdiam X+16:ℝ) ≤ J by linarith)
  exact shift k d J hor hv hp X h ω ⟨ne,lt_min (by omega) (by omega)⟩ (FH.CN.fits_small ne a b) pin ex cl look
end FH.RiskH.NP.Hull
#print axioms FH.RiskH.NP.Hull.term
