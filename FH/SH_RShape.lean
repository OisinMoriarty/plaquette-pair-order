/-
  Tile sizes and standard-face estimates throughout the recursion.
  Standard lateral counts are small, uniformly in all slot choices.
-/
import FH.SH_RStep
import FH.SH_RKernel
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open FH.QG.SH.B Finset
variable {T : Tile}

theorem Node.empty (n : Node Pal P c Q lam h x D W r I u)
    (hf : T.f.temporal = true) (hi : T.f ∉ I) : onTile W r T = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun a ha h => ?_
  have e : a.f = T.f := (of_decide_eq_true h).1
  have := ((n.data.wf a ha).2.2.2.1 (n.half _ ha (e ▸ hi))).1
  rw [e,hf] at this
  contradiction

theorem Node.feet (n : Node Pal P c Q lam h x D W r I u) : FeetOn W r :=
  feetOn_of_wf r n.data.wf (fun a ha => n.foot a (List.mem_filter.1 ha).1)

namespace Setup
variable (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
include H n

theorem standard (ht : T ∈ allTiles P.B W) (hf : T.f ∉ I) :
    |flux P W r T| + 2 ≤ T.width W ^ 2 / 500 := by
  have hu := (n.anch.whole (H.x0.le) hf).trans H.tiny
  have hm := mul_le_mul_of_nonneg_right hu (sq_nonneg (T.width W))
  have h1 := (n.data.std T.f hf).r1 T ht rfl
  have h2 := abs_add_le (flux P W r T - u T.f * T.width W ^ 2) (u T.f * T.width W ^ 2)
  rw [sub_add_cancel, abs_mul (u T.f), abs_of_nonneg (sq_nonneg (T.width W))] at h2
  have h3 : 8192^2 ≤ T.width W ^ 2 := by gcongr; exact H.wk n ht
  linarith only [h1,h2,hm,h3]

theorem shape (ht : T ∈ allTiles P.B W) (hf : T.f.temporal = true) :
    ∃ (z : Site) (L1 L2 : ℕ), 16 ≤ L1 ∧ 16 ≤ L2 ∧
      T.sites W = Ico z.1 (z.1 + L1) ×ˢ Ico z.2 (z.2 + L2) ∧
      3 / 5 * T.width W ^ 2 ≤ (T.sites W).card := by
  obtain ⟨hw,hw1,hw2,_⟩ := n.near
  obtain ⟨_,hk1,hk2⟩ := mem_tilesAt_D.1 (mem_allTiles ht).2
  have h1 := tile_width _ W.ph.up1 _ _ hw.1 hw.2.2.1 _ _ hw1 T.j T.k1 hk1
  have h2 := tile_width _ W.ph.up2 _ _ hw.2.1 hw.2.2.2 _ _ hw2 T.j T.k2 hk2
  have hs := H.wk n ht
  have hh := div_le_div_of_nonneg_right (H.kn n) (show 0 ≤ (2:ℝ)^T.j by positivity)
  have he : W.s / 8 / 2 ^ T.j = T.width W / 8 := by unfold Tile.width; ring
  rw [he] at hh
  have hx : 4 / 5 * T.width W ≤ (xp W T.j (T.k1+1) : ℝ) - xp W T.j T.k1 := by
    rw [← Int.cast_sub]
    unfold xp
    unfold Tile.width at *
    linarith only [hs,hh,(abs_lt.1 h1).1]
  have hy : 4 / 5 * T.width W ≤ (yp W T.j (T.k2+1) : ℝ) - yp W T.j T.k2 := by
    rw [← Int.cast_sub]
    unfold yp
    unfold Tile.width at *
    linarith only [hs,hh,(abs_lt.1 h2).1]
  have pos (x y : ℤ) (h : 4 / 5 * T.width W ≤ (x:ℝ) - y) : 16 ≤ x-y := by
    exact_mod_cast (show (16:ℝ) ≤ (x:ℝ) - y by linarith only [hs,h])
  have px := pos _ _ hx
  have py := pos _ _ hy
  refine ⟨(xp W T.j T.k1, yp W T.j T.k2), (xp W T.j (T.k1+1) - xp W T.j T.k1).toNat,
    (yp W T.j (T.k2+1) - yp W T.j T.k2).toNat, by omega,by omega,?_,?_⟩
  · rw [tile_box hw hf hk1 hk2]
    dsimp only
    congr 2 <;> omega
  rw [tile_card hw hf hk1 hk2]
  have hp : 0 ≤ 4 / 5 * T.width W := by linarith
  exact le_trans (by nlinarith only [sq_nonneg (T.width W)]) (mul_le_mul hx hy hp (hp.trans hx))

theorem card : 3 / 5 * W.s ^ 2 ≤ (W.sites.card:ℝ) := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := H.shape n (FH.X.top_mem _ _ .tlo) rfl
  rw [A.top_width,FH.X.top,top_sites rfl] at hc
  exact hc

theorem mass : 16 ≤ W.sites.card := by
  have hl : 8192^2 ≤ W.s^2 := by gcongr; exact H.size n
  exact_mod_cast (show (16:ℝ) ≤ W.sites.card by linarith only [hl,H.card n])

theorem dimensions :
    16 ≤ W.L1 ∧ 16 ≤ W.L2 ∧ (W.L1:ℝ) ≤ 2 * W.s ∧ (W.L2:ℝ) ≤ 2 * W.s ∧
      W.s / 2 ≤ W.len ∧ W.len ≤ 2 * W.s := by
  obtain ⟨_,hw1,hw2,hw3⟩ := n.near
  have h1 := abs_le.1 hw1
  have h2 := abs_le.1 hw2
  have h3 := abs_le.1 hw3
  have hk := H.kn n
  have hs := H.size n
  exact ⟨by exact_mod_cast (show (16:ℝ) ≤ W.L1 by linarith),
    by exact_mod_cast (show (16:ℝ) ≤ W.L2 by linarith),
    by linarith, by linarith, by linarith, by linarith⟩


theorem standard_leaf (ht : T ∈ tilesAt (lastLevel P.B W.s)) (hf : T.f ∉ I) :
    (KP W r T : ℝ) ≤ T.width W ^ 2 / 500 := by
  cases he : T.f.temporal
  · exact (A.port_count P he ((n.data.std _ hf).lat he T ht rfl)).trans
      (H.standard n (A.leaf_mem ht) hf)
  · rw [KP,n.empty he hf,List.length_nil,Nat.cast_zero]
    positivity

end Setup
#print axioms Setup.standard_leaf
#print axioms Setup.dimensions
end FH.QG.SH.R
