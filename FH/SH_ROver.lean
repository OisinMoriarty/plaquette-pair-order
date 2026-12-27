/-
  Reduced test-seven charge. RawFrom gives a witness tile in the
  root but does not assert injectivity. Two relevant tiles assigned
  to one witness have a common action and equal width. The partition
  of the face at their common level forces equality.
-/
import FH.SH_RTiles
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
variable {T U : Tile} {C : ℝ}

theorem same_tile (hn : W.OnLattice) (hw : 0 < W.s) (hf : FeetOn W r)
    (ht : 0 < KP W r T) (ho : onTile W r T = onTile W r U)
    (he : T.width W = U.width W) : T = U := by
  classical
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos ht
  have ha' : a ∈ onTile W r U := ho ▸ ha
  obtain ⟨hm,h1⟩ := List.mem_filter.1 ha
  obtain ⟨hff,hft⟩ := of_decide_eq_true h1
  obtain ⟨hff',hft'⟩ := of_decide_eq_true (List.mem_filter.1 ha').2
  have ej : T.j = U.j := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    rw [Tile.width,Tile.width,div_eq_div_iff (by positivity) (by positivity)] at he
    exact mul_left_cancel₀ hw.ne' he.symm
  obtain ⟨f,j,k,l⟩ := T
  obtain ⟨g,i,m,o⟩ := U
  dsimp only at hff hff' ej
  subst f g i
  obtain ⟨k1,_,k2,_,-,uniq⟩ := tile_partition hn a.f j a.foot (hf a hm)
  obtain ⟨rfl,rfl⟩ := uniq k l hft
  obtain ⟨rfl,rfl⟩ := uniq m o hft'
  rfl

theorem over_total (hn : W.OnLattice) (hw : 0 < W.s) (hf : FeetOn W r)
    (hQ : 0 ≤ Q.s) (hr : RawFrom P.B Q lam W r I) (D : ℝ) (hC : 0 ≤ C) :
    ledger P 0 (overCost D C) W r I ≤ ∑ T ∈ allTiles P.B Q, overCost D C Q lam T := by
  classical
  let s := (allTiles P.B W).filter fun T => T.f ∈ I
  let t := s.filter fun T => 0 < KP W r T
  have eq : ledger P 0 (overCost D C) W r I = ∑ T ∈ t, overCost D C W r T := by
    simp only [ledger,RS,add_zero,zero_le,and_true,id_eq]
    refine (sum_subset (filter_subset _ s) ?_).symm
    intro T hm ht
    have hk : KP W r T = 0 := Nat.eq_zero_of_not_pos fun h => ht (mem_filter.2 ⟨hm,h⟩)
    simp [overCost,hk,mul_nonneg hC (sq_nonneg (T.width W))]
  have hm : ∀ T ∈ t, ∃ U ∈ allTiles P.B Q, U.width Q = T.width W ∧ onTile Q lam U = onTile W r T :=
    fun T hT => by
      obtain ⟨hm,hf⟩ := mem_filter.1 (mem_filter.1 hT).1
      obtain ⟨U,hU,-,-,he,ho,-⟩ := hr _ hm hf
      exact ⟨U,hU,he,ho⟩
  have : Nonempty Tile := ⟨FH.X.top .tlo⟩
  choose! g hg he ho using hm
  have hi : Set.InjOn g t := by
    intro T ht U hu e
    exact same_tile hn hw hf (mem_filter.1 ht).2
      (by rw [← ho T ht,e,ho U hu]) (by rw [← he T ht,e,he U hu])
  rw [eq]
  calc
    _ = ∑ T ∈ t.image g, overCost D C Q lam T := by
      rw [sum_image hi]
      refine sum_congr rfl fun T hT => ?_
      rw [overCost,overCost,he T hT,KP,KP,ho T hT]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hg)
      fun T _ _ => (over_local P D C).nn hQ lam T

#print axioms over_total
end FH.QG.SH.R
