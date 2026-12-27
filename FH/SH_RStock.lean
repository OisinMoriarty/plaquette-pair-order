/-
  Control the entire signed stock, even for unbounded chronological
  lists of caps on a raw face. This gives the exact hypotheses of
  the rectangular, unpinned terminal kernel lemma.
-/
import FH.SH_RCount
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
namespace Setup
variable (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
include H n

theorem face_dn (f : Face) (θ : ℝ) :
    |(sumDn ((onTile W r (FH.X.top f)).filter fun a => decide (a.t < θ)) : ℝ)| ≤ W.s^2/100 := by
  by_cases hi : f ∈ I
  · cases ht : f.temporal with
    | true => exact H.pref_t n hi ht θ
    | false =>
      have hbad := n.good hi
      unfold Bad at hbad
      have he : (FH.X.top f).f = f := rfl
      simp only [he,ht,Bool.false_eq_true,if_false,A.top_width,not_exists,not_or,not_lt] at hbad
      have hm := mul_le_mul_of_nonneg_right (H.hx.trans H.hx1) (sq_nonneg W.s)
      linarith only [(hbad θ).1,hm,sq_nonneg W.s]
  · let l := onTile W r (FH.X.top f)
    have he : |(sumDn (l.filter fun a => decide (a.t < θ)) : ℝ)| ≤ 2 * l.length := by
      have hm : |sumDn (l.filter fun a => decide (a.t < θ))| ≤ 2 * (l.length:ℤ) :=
        (abs_sumDn_le _).trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (List.length_filter_le _ _))
          (by decide))
      exact_mod_cast hm
    have hc : (l.length:ℝ) ≤ W.s^2/500 := H.std_count n hi
    exact he.trans (by linarith only [hc,sq_nonneg W.s])

theorem stock : Stock P W r (W.s^2/100) := by
  have hs := H.size n
  have h2 : 8192^2 ≤ W.s^2 := by gcongr
  obtain ⟨hx,hy,-,-,ht,-⟩ := H.dimensions n
  refine ⟨⟨W.x1,W.x2,W.L1,W.L2,by omega,by omega,le_rfl,rfl⟩,by linarith,
    by linarith only [H.card n,h2], H.endpoint n .tlo rfl,H.endpoint n .thi rfl,
    H.mobile n .tlo rfl,H.mobile n .thi rfl,n.data.wf,fun θ => ?_,n.data.net,n.data.par⟩
  rw [R7.face_sum,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f : Face, W.s^2/100 := by
      refine sum_le_sum fun f _ => ?_
      have he := H.face_dn n f θ
      rw [FH.X.top,B.root_side n.feet,B.side,swap_filter] at he
      exact he
    _ ≤ _ := by
      rw [sum_const,card_univ,show Fintype.card Face = 6 by decide,nsmul_eq_mul]
      norm_num
      linarith only [sq_nonneg W.s]

end Setup
#print axioms Setup.stock
end FH.QG.SH.R
