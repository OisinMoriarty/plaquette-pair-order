/- Empty flag lists remain legal after moving the old-flag cutoff beyond the parent. -/
import FH.I17_Control
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}

def unflag (c : Case) : Case := {c with r₀ := max c.r₀ (c.D + 1)}

theorem flags_mono (h : FlagsOk c.P (unflag c).r₀ s Q Fl) : FlagsOk c.P c.r₀ s Q Fl :=
  {h with scale := fun F hF =>
    ⟨(le_max_left ..).trans (h.scale F hF).1,(h.scale F hF).2⟩}

theorem prior_unflag {Y : Fixd} (h : FH.U.SPrior rk Y c) : FH.U.SPrior rk Y (unflag c) := by
  obtain ⟨a,b,d,e,f,g⟩ := h.par
  refine ⟨h.same,h.std,⟨a,b,d.trans (le_max_left ..),e,f,g⟩,h.c11,?_,?_,h.L,h.d4⟩
  · intro x i j Q H Ha u lam E G Fl z hq hS hp h9 h10 ha hcap he hg hb hc hf
    exact h.F x i j Q H Ha u lam E G Fl z hq hS hp h9 h10 ha hcap he hg hb hc (flags_mono hf)
  · intro x i j Q H Ha u lam E G Fl hq hS hp h9 h10 ha he hg hc hf
    exact h.P x i j Q H Ha u lam E G Fl hq hS hp h9 h10 ha he hg hc (flags_mono hf)

theorem unflag_lt (h : w ≤ c.D) : w < (unflag c).r₀ := by
  exact lt_of_lt_of_le (show w < c.D + 1 by linarith) (le_max_right ..)

#print axioms prior_unflag
end FH.I17
