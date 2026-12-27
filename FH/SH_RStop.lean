/-
  A raw terminal is either at elementary scale or has a bad
  first-level tile. Test seven on the root pays the unsigned count
  in excess of the area allowance on each of its raw faces.
-/
import FH.SH_RMass
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
variable {C U : ℝ} {d : ℝ → ℝ} {z : V8 → Record}

open Finset
namespace Setup
variable (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
include H n

theorem stopped (hi : I.Nonempty) (hs : ¬ cut P h W r I) :
    W.s ≤ 2 * D ∧ W.s^3 ≤ basis P h W r I := by
  have hw : 0 < W.s := by linarith [H.size n]
  have hb : 0 ≤ 2 * (P.B:ℝ) * I.card * W.s^2 := by positivity
  rcases lt_or_ge W.s (2 * (P.B:ℝ)) with hsmall|hbig
  · refine ⟨by linarith [H.largeD],?_⟩
    have he := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) P.B) (A.card_real hi)
    have h0 : W.s ≤ 2 * P.B * I.card := by linarith only [hsmall,he]
    unfold basis
    linarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg W.s),(bad_local P h).nonneg hw.le 0 r I]
  unfold cut at hs
  have hs := not_and.mp hs hbig
  push Not at hs
  obtain ⟨v,f,hv,hf,hbad⟩ := hs
  have hm : A.quarter v f ∈ allTiles P.B W := emb_mem H.B_pos hbig v (FH.X.top_mem _ _ _)
  have he : (A.quarter v f).f ∈ I := by rw [A.quarter,emb_f];exact hf
  have hw' : (A.quarter v f).width W = W.s/2 := by
    rw [A.quarter,emb_width,Tile.width,ch_s]
    simp
  have hd := n.bad _ hm he hbad
  have hu := (bad_local P h).charge hw.le hm he (Nat.zero_le _) r
  rw [badCost,if_pos hbad,hw'] at hu
  rw [hw'] at hd
  exact ⟨by linarith only [hd],by unfold basis;linarith only [hu,hb]⟩

theorem cost_count (hi : I.Nonempty) (hs : ¬ cut P h W r I) (hc : 0 ≤ C) :
    W.s^3 ≤ R.mass P h D C W r I ∧
      W.s * r.acts.length ≤ 6 * R.mass P h D C W r I := by
  have hw : 0 < W.s := by linarith [H.size n]
  have he := H.stopped n hi hs
  have h0 := basis_nn P h hw.le r I
  have h1 := (over_local P D C).nonneg hw.le 0 r I
  have hz : W.s^3 ≤ R.mass P h D C W r I := by
    unfold R.mass
    linarith only [he.2,h1,mul_nonneg hc h0]
  refine ⟨hz,?_⟩
  have hface (f : Face) : W.s * KP W r (FH.X.top f) ≤ R.mass P h D C W r I := by
    by_cases hf : f ∈ I
    · have h2 := (over_local P D C).charge hw.le (FH.X.top_mem _ _ f) hf (Nat.zero_le _) r
      rw [overCost,A.top_width,if_pos (by linarith only [hw,he.1] : W.s ≤ 3 * D)] at h2
      have h3 := mul_le_mul_of_nonneg_left (le_max_right 0
        ((KP W r (FH.X.top f):ℝ) - C * W.s^2)) hw.le
      unfold R.mass
      linarith only [h2,h3,h0,mul_le_mul_of_nonneg_left he.2 hc]
    · have h2 := mul_le_mul_of_nonneg_left (H.std_count n hf) hw.le
      linarith only [h2,hz,pow_nonneg hw.le 3]
  rw [faces_length n.feet,mul_sum]
  have hh := sum_le_sum fun f (_ : f ∈ (univ : Finset Face)) => hface f
  rw [sum_const,card_univ,show Fintype.card Face = 6 by decide,nsmul_eq_mul] at hh
  exact_mod_cast hh

end Setup
#print axioms Setup.cost_count
end FH.QG.SH.R
