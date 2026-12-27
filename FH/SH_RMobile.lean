/-
  Endpoint words meet the source, target and mobility tests. For
  raw faces use the good top tile itself. For standard faces the
  available palette supplies mobility on one elementary tile.
-/
import FH.SH_RShape
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
variable {f : Face} {T : Tile}

theorem Node.good (n : Node Pal P c Q lam h x D W r I u) (hi : f ∈ I) :
    ¬ Bad P h W r (FH.X.top f) :=
  n.data.root _ (by simp [FH.X.top,tilesAt]) hi

theorem Node.good_t (n : Node Pal P c Q lam h x D W r I u) (hi : f ∈ I)
    (hf : f.temporal = true) :
    |(NP W (if f = .tlo then r.wlo else r.whi) (FH.X.top f) : ℝ) -
      P.ν * ((FH.X.top f).sites W).card| ≤ h * W.s^2 ∧
    |flux P W r (FH.X.top f)| ≤ h * W.s^2 ∧
    Mobile ((FH.X.top f).sites W) (if f = .tlo then r.wlo else r.whi) := by
  have hm := n.good hi
  unfold Bad at hm
  have he : (FH.X.top f).f = f := rfl
  simpa only [he,hf,if_true,A.top_width,not_or,not_lt,not_not] using hm

namespace Setup
variable (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
include H n

theorem mobile_leaf (ht : T ∈ tilesAt (lastLevel P.B W.s))
    (hf : T.f.temporal = true) (hi : T.f ∉ I) :
    Mobile (T.sites W) (if T.f = .tlo then r.wlo else r.whi) := by
  obtain ⟨z,l,m,h1,h2,he,hc⟩ := H.shape n (A.leaf_mem ht) hf
  obtain ⟨π,hπ⟩ := (n.data.std T.f hi).tem hf T ht rfl
  have hf' := H.standard n (A.leaf_mem ht) hi
  have hd := A.count_bound H.hd hf (n.empty hf hi)
  have hb : |(NP W (if T.f = .tlo then r.wlo else r.whi) T : ℝ) - (T.sites W).card| ≤
      (T.sites W).card / 2 := by
    unfold NP
    linarith only [hc,hf',hd,sq_nonneg (T.width W)]
  have hm := Pal.tw_ok z l m (NP W (if T.f = .tlo then r.wlo else r.whi) T) π h1 h2
  dsimp only at hm
  rw [← he] at hm
  exact mobile_congr (fun x hx => (hπ x hx).symm) (hm hb).2.2

theorem mobile (f : Face) (hf : f.temporal = true) :
    Mobile W.sites (if f = .tlo then r.wlo else r.whi) := by
  classical
  by_cases hi : f ∈ I
  · have h := ((n.good_t hi hf).2.2)
    rw [FH.X.top,B.top_sites hf] at h
    exact h
  let T : Tile := ⟨f,lastLevel P.B W.s,0,0⟩
  have hm : T ∈ tilesAt (lastLevel P.B W.s) := mem_tilesAt_D.2 ⟨rfl,by dsimp [T]; positivity,
    by dsimp [T]; positivity⟩
  exact A.mobile_up (show T.sites W ⊆ W.sites from filter_subset _ _) (H.mobile_leaf n hm hf hi)


theorem endpoint (f : Face) (hf : f.temporal = true) :
    |(count W.sites (if f = .tlo then r.wlo else r.whi) : ℝ) - P.ν * W.sites.card| ≤
      W.s^2 / 100 := by
  by_cases hi : f ∈ I
  · have h := (n.good_t hi hf).1
    rw [NP,FH.X.top,B.top_sites hf] at h
    have h1 := mul_le_mul_of_nonneg_right (H.hx.trans H.hx1) (sq_nonneg W.s)
    linarith only [h,h1,sq_nonneg W.s]
  have h := H.standard n (FH.X.top_mem _ _ f) hi
  rw [A.temporal_flux P hf (n.empty hf hi), A.top_width,FH.X.top,B.top_sites hf] at h
  linarith only [h,sq_nonneg W.s]

end Setup
#print axioms Setup.endpoint
#print axioms Setup.mobile
end FH.QG.SH.R
