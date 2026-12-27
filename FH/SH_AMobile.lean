/-
  Mobility follows from the inherited top tile or any one elementary
  tile of a standard time face. The total unsigned count bounds the
  change of stock over an arbitrary sublist, regardless of its order.
-/
import FH.SH_AShape
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {c : DConst} {Pal : Palette} {T : Tile}
    {Q W : Box} {lam r : Record} {a R δ M : ℝ} {i : ℕ}
    {I : Finset Face} {u : Face → ℝ} {f : Face}

theorem mobile_up {U V : Finset Site} {w : Word} (h : U ⊆ V) : Mobile U w → Mobile V w := by
  rintro (⟨x,hx,he⟩ | ⟨x,hx,y,hy,he⟩)
  · exact .inl ⟨x,h hx,he⟩
  · exact .inr ⟨x,h hx,y,h hy,he⟩

theorem temporal_flux (P : Params) (ht : T.f.temporal = true)
    (he : onTile W r T = []) :
    |flux P W r T| =
      |(count (T.sites W) (if T.f = .tlo then r.wlo else r.whi) : ℝ) - P.ν * (T.sites W).card| := by
  have hd : sumDn (onTile W r T) = 0 := by rw [he]; rfl
  unfold flux
  cases hf : T.f <;> simp [hf,Face.temporal,hd,NP] at ht ⊢
  exact abs_sub_comm _ _

theorem count_bound (hd : D1 P c) (ht : T.f.temporal = true) (he : onTile W r T = []) :
    |(count (T.sites W) (if T.f = .tlo then r.wlo else r.whi) : ℝ) - (T.sites W).card| ≤
      |flux P W r T| + (T.sites W).card / 400 := by
  rw [temporal_flux P ht he]
  have h1 := abs_le.1 hd.nu
  have h2 := mul_le_mul_of_nonneg_right h1.1 (Nat.cast_nonneg (α := ℝ) (T.sites W).card)
  have h3 := mul_le_mul_of_nonneg_right h1.2 (Nat.cast_nonneg (α := ℝ) (T.sites W).card)
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((count (T.sites W)
    (if T.f = .tlo then r.wlo else r.whi) : ℝ) - P.ν * (T.sites W).card),
    neg_le_abs ((count (T.sites W) (if T.f = .tlo then r.wlo else r.whi) : ℝ) - P.ν * (T.sites W).card)]

namespace Setup
variable (H : Setup Pal P c Q lam a R δ M) (n : Node Pal P c Q lam a R δ M i W r I u)
include H n

theorem mobile_leaf (ht : T ∈ tilesAt (lastLevel P.B W.s))
    (hf : T.f.temporal = true) (hi : T.f ∉ I) :
    Mobile (T.sites W) (if T.f = .tlo then r.wlo else r.whi) := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  obtain ⟨z,l,m,h1,h2,he,hc⟩ := H.shape n (leaf_mem ht) hf
  obtain ⟨π,hπ⟩ := (nn.reg T.f hi).tem hf T ht rfl
  have hf' := H.standard n (leaf_mem ht) hi
  have hd := count_bound H.hd hf (empty_tem hf nn.wf n.half)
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
  · have h := (H.raw_at n (FH.X.top_mem _ _ _) hi (by rw [top_width]; exact n.size)).mob hf
    rw [FH.X.top,B.top_sites hf] at h
    exact h
  let T : Tile := ⟨f,lastLevel P.B W.s,0,0⟩
  have hm : T ∈ tilesAt (lastLevel P.B W.s) := mem_tilesAt_D.2 ⟨rfl,by dsimp [T]; positivity,
    by dsimp [T]; positivity⟩
  exact mobile_up (show T.sites W ⊆ W.sites from filter_subset _ _) (H.mobile_leaf n hm hf hi)

theorem stock {G : List (List Action)} (hp : G.flatten.Perm r.acts) :
    T8.stock W.sites (count W.sites r.wlo) G := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  have h0 := count_bound H.hd (T := FH.X.top .tlo) rfl (empty_tem rfl nn.wf n.half)
  have h1 := H.top_flux n .tlo
  rw [FH.X.top,B.top_sites rfl,if_pos rfl] at h0
  intro j
  have hl : (G.take j).flatten.length ≤ r.acts.length :=
    (List.take_sublist j G).flatten.length_le.trans_eq hp.length_eq
  have hd : |(sumDn (G.take j).flatten : ℝ)| ≤ 2 * r.acts.length := by
    have := abs_sumDn_le (G.take j).flatten
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) (by decide))
  rw [Int.cast_add,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by
    unfold FH.X.top at h1
    linarith only [h0,h1,hd,H.count_small n,H.card n,sq_nonneg W.s])

end Setup
#print axioms Setup.mobile
#print axioms Setup.stock
end FH.QG.SH.A
