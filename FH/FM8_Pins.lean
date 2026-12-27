/-
FH.FM8_Pins. The compulsory pin factor cancels the admitted wall term, including the limit of zero activity.
-/
import FH.BP_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

def debt (c : Case) (w : Wit) := if w.adm then Hm c.Hact w.m else 0

theorem debt_lower (h : U.WitOk rk w c Cb) :
    ((c.P.p*w.Q.vol-w.B:ℝ):EReal) ≤ logZ (w.mass rk c fun _ => 1) + (debt c w:EReal) := by
  have a := h.big
  unfold debt
  by_cases e : w.adm = true
  · rw [if_pos e]; rwa [if_pos e] at a
  · rw [if_neg e]; rw [if_neg e] at a;exact_mod_cast a

theorem debt_fin (h : U.WitOk rk w c Cb) (b : B9 c.P c.D c.H c.Hact) : debt c w ≠ ⊤ := by
  unfold debt
  split
  next a =>
    have ha := h.wall
    rw [if_pos a] at ha
    by_cases ht : c.Hact = ⊤
    · have u : c.H = ⊤ := top_unique (ht ▸ b.2)
      have m : w.m = 0 := ha.1.2.2.1.2.2.2 u
      simp [Hm,m]
    exact ENNReal.mul_ne_top ht (ENNReal.natCast_ne_top _)
  exact ENNReal.zero_ne_top

theorem forced (h : U.WitOk rk w c Cb) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (a : path c.P w.Q c.g w.b c.Φ w.ext w.wall w.G ts ev ≠ 0) :
    c.g^(B.nPin ev + nSrc w.Q w.G) ≤ Real.exp (-(debt c w).toReal) := by
  obtain ⟨hg,hg'⟩ := U.gOf_nn c.Hact
  unfold debt
  split
  next z =>
    have hw := h.wall
    rw [if_pos z] at hw
    obtain ⟨⟨wf,ad,_⟩,hc⟩ := hw
    have p := U.pins_ge h.graph.toGraphOk hc ad (fun a m => (wf a m).1) a
    refine (pow_le_pow_of_le_one hg hg' p).trans ?_
    unfold Hm
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast]
    by_cases i : c.Hact = ⊤
    · rw [i,ENNReal.toReal_top,zero_mul,neg_zero,Real.exp_zero]
      exact pow_le_one₀ (gOf_nn ⊤).1 (gOf_nn ⊤).2
    unfold gOf
    rw [if_neg i,← Real.exp_nat_mul]
    exact le_of_eq (by congr 1;unfold Wit.m;ring)
  simpa using pow_le_one₀ hg hg' (n:= B.nPin ev + nSrc w.Q w.G)
#print axioms forced
#print axioms debt_fin
end FH.FM8
