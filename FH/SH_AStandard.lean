/-
  Fast uniform estimates for standard faces and top inherited tiles.
  The number of actions, including opposite signed pairs, is small
  compared with the area even if all times are in one group.
-/
import FH.SH_ATiles
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {c : DConst} {Pal : Palette} {T : Tile}
    {Q W : Box} {lam r : Record} {a R δ M : ℝ} {i : ℕ}
    {I : Finset Face} {u : Face → ℝ} {f : Face}

theorem leaf_mem (ht : T ∈ tilesAt (lastLevel P.B W.s)) : T ∈ allTiles P.B W :=
  mem_biUnion.2 ⟨_,mem_range.2 (Nat.lt_succ_self _),ht⟩
theorem root_tile (ht : T ∈ tilesAt 0) (he : T.f = f) : T = FH.X.top f := by
  obtain ⟨g,j,l,m⟩ := T
  obtain ⟨hj,hl,hm⟩ := mem_tilesAt_D.1 ht
  simp only [pow_zero] at hj hl hm
  dsimp only at he
  subst g j
  rw [show l = 0 by omega, show m = 0 by omega]
  rfl
theorem top_width (W : Box) (f : Face) : (FH.X.top f).width W = W.s := by
  simp [FH.X.top,Tile.width]

namespace Setup
variable (H : Setup Pal P c Q lam a R δ M) (n : Node Pal P c Q lam a R δ M i W r I u)
include H n
theorem size : 8192 ≤ W.s := H.Rbig.trans n.size
theorem side : (P.B:ℝ) ≤ W.s := H.cut.trans n.size
theorem wk (ht : T ∈ allTiles P.B W) : 8192 ≤ T.width W :=
  (B8 H.hd).trans (width_ge H.B_pos (H.side n) ht)
theorem kn : Kn c W.s ≤ W.s / 8 := kn_le H.hd (H.size n) (H.side n)
theorem standard (ht : T ∈ allTiles P.B W) (hf : T.f ∉ I) :
    |flux P W r T| + 2 ≤ T.width W ^ 2 / 100 := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  have hu := (n.anch.whole (rate_nn H.ha _) hf).trans (H.tiny _ n.size).1
  have hm := mul_le_mul_of_nonneg_right hu (sq_nonneg (T.width W))
  have h1 := (nn.reg T.f hf).r1 T ht rfl
  have h2 := abs_add_le (flux P W r T - u T.f * T.width W ^ 2) (u T.f * T.width W ^ 2)
  rw [sub_add_cancel, abs_mul (u T.f), abs_of_nonneg (sq_nonneg (T.width W))] at h2
  have h3 : 8192^2 ≤ T.width W ^ 2 := by gcongr; exact H.wk n ht
  linarith only [h1,h2,hm,h3]

theorem top_flux (f : Face) : |flux P W r (FH.X.top f)| ≤ W.s ^ 2 / 100 := by
  have hh := FH.X.top_mem P.B W f
  by_cases hf : f ∈ I
  · have h := (H.raw_at n hh hf (by rw [top_width]; exact n.size)).fl
    rw [top_width] at h
    have hm := (le_mul_of_one_le_left (rate_nn H.ha _) large_one).trans (H.tiny _ n.size).1
    exact h.trans ((mul_le_mul_of_nonneg_right (by linarith only [hm] : rate a W.s ≤ 1/100)
      (sq_nonneg _)).trans (by linarith))
  have := H.standard n hh hf
  rw [top_width] at this
  linarith only [this]

theorem count_small : (r.acts.length:ℝ) ≤ 6 * W.s ^ 2 / 100 := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  have feet : FeetOn W r := feetOn_of_wf r nn.wf (fun a ha => nn.foot a (List.mem_filter.1 ha).1)
  refine full_count nn.near.1 feet ?_
  intro f
  cases ht : f.temporal
  · by_cases hf : f ∈ I
    · refine ⟨0,fun T hT he => ?_⟩
      rw [root_tile hT he]
      exact (H.raw_at n (FH.X.top_mem _ _ _) hf (by rw [top_width]; exact n.size)).cnt ht
    refine ⟨lastLevel P.B W.s,fun T hT he => ?_⟩
    exact (port_count P (he ▸ ht) ((nn.reg f hf).lat ht T hT he)).trans
      (H.standard n (leaf_mem hT) (he ▸ hf))
  refine ⟨0,fun T hT he => ?_⟩
  rw [KP,empty_tem (show T.f.temporal = true by rw [he,ht]) nn.wf n.half,List.length_nil,Nat.cast_zero]
  positivity

end Setup
#print axioms Setup.count_small
#print axioms Setup.top_flux
end FH.QG.SH.A
