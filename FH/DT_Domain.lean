/-
FH.DT_Domain. A fundamental domain adapted to a cut at any spatial offset
and any phase. Its temporal indices start at the ceiling of the cut time.
Every cell wholly inside the cut belongs to the domain. Every domain cell
meets the cut box, even for phases arbitrarily close to a plane.
-/
import FH.DT_Agree
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
def fund (m : ℕ) (y : Site × ℝ) : Finset Cell :=
  bxS m y.1 ×ˢ Finset.Ico ⌈y.2⌉ (⌈y.2⌉ + m)
def redC (m : ℕ) (z : Cell) : Cell := (FHG.redT m z.1, z.2 % m)
def shC (a : Site) (j : ℤ) (z : Cell) : Cell := (tr a z.1, z.2 + j)

theorem fund_card (m : ℕ) (y : Site × ℝ) : (fund m y).card = m ^ 3 := by
  unfold fund
  rw [Finset.card_product, card_bxS, Int.card_Ico]
  simp; ring

section
variable {m : ℕ} (hm : 0 < m) {y : Site × ℝ}
include hm

theorem fund_cm {z : Cell} (h : z ∈ fund m y) : BR.cm (cutBox m hm y) z := by
  obtain ⟨hx,ht⟩ := Finset.mem_product.1 h
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.1 ht
  refine ⟨hx,show y.2 < (z.2 : ℝ) + 1 from ?_,show (z.2 : ℝ) < y.2 + m from ?_⟩
  · linarith [Int.ceil_le.1 hl]
  · have h1 : z.2 - m < ⌈y.2⌉ := by omega
    rw [Int.lt_ceil] at h1; push_cast at h1; linarith

theorem inside_fund {X : Finset Cell} (h : (cutBox m hm y).inside X) : X ⊆ fund m y := by
  intro z hz
  have h1 : y.2 ≤ (z.2 : ℝ) := ((h z hz).2 (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl,by linarith⟩)).1
  have h2 : (z.2 : ℝ) < y.2 + m := (ins_cm h hz).2.2
  refine Finset.mem_product.2 ⟨(h z hz).1, Finset.mem_Ico.2 ⟨Int.ceil_le.2 h1,?_⟩⟩
  have h3 : z.2 - m < ⌈y.2⌉ := Int.lt_ceil.2 (by push_cast; linarith)
  omega

theorem sum_redC (y : Site × ℝ) (g : Cell → ℝ) :
    ∑ z ∈ fund m y, g (redC m z) = ∑ z ∈ FHG.tcells m m, g z := by
  let inv := fun z : Cell => (lf m y.1 z.1, liftZ m ⌈y.2⌉ z.2)
  have lz := lfZ hm ⌈y.2⌉
  refine Finset.sum_nbij' (redC m) inv (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) fun z _ => rfl
  · exact Finset.mem_product.2 ⟨red_bx hm _,Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
  · exact Finset.mem_product.2 ⟨lf_mem hm _, Finset.mem_Ico.2 ⟨(lz _).1,(lz _).2.1⟩⟩
  · obtain ⟨hx,ht⟩ := Finset.mem_product.1 hz
    refine Prod.ext ((lf_eq hm hx).2 (red_red z.1)) (uniqZ hm ⟨(lz _).1,(lz _).2.1⟩ (Finset.mem_Ico.1 ht) ?_)
    rw [(lz _).2.2]; simp [redC]
  · obtain ⟨hx,ht⟩ := Finset.mem_product.1 hz
    have h : z.2 % m = z.2 := Int.emod_eq_of_lt (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2
    exact Prod.ext ((red_lf hm z.1).trans (bx_red hx)) ((lz _).2.2.trans h)

theorem center (he : Even m) (y0 : 0 ≤ y.2) (y1 : y.2 < m) {z : Cell} (hz : z ∈ fund m y) :
    ∃ a j, Period m y.1 a j ∧ shC a j z = redC m z := by
  let a : Site := (- (z.1.1 / (m : ℤ)) * (m : ℤ), - (z.1.2 / (m : ℤ)) * (m : ℤ))
  let j : ℤ := if z.2 < m then 0 else -(m : ℤ)
  have em : Even (m : ℤ) := by exact_mod_cast he
  obtain ⟨hx,ht⟩ := Finset.mem_product.1 hz
  have h1 : 0 ≤ ⌈y.2⌉ := Int.ceil_nonneg y0
  have h2 : ⌈y.2⌉ ≤ (m : ℤ) := Int.ceil_le.2 (by push_cast; exact y1.le)
  have r : ∀ u : ℤ, u + -(u / m) * (m : ℤ) = u % m := fun u => by
    rw [neg_mul, mul_comm (_ / _)]
    linarith [Int.emod_add_mul_ediv u m]
  have az : tr a z.1 = FHG.redT m z.1 := Prod.ext (r _) (r _)
  refine ⟨a,j,⟨?_,?_,?_,em.mul_left _,em.mul_left _⟩,Prod.ext az ?_⟩
  · unfold j; split <;> simp
  · intro x
    exact Prod.ext (Int.add_mul_emod_self_right _ _ _) (Int.add_mul_emod_self_right _ _ _)
  · intro x h
    have b1 := mem_bxS.1 h
    have b2 := mem_bxS.1 hx
    have b3 : tr a z.1 ∈ bxS m (0,0) := by rw [az]; exact red_bx hm _
    have b4 := mem_bxS.1 b3
    simp only [FHG.winS, tr, Equiv.coe_fn_mk] at b4 ⊢
    omega
  · have b := Finset.mem_Ico.1 ht
    change z.2 + j = z.2 % m
    unfold j
    split_ifs with hh
    · rw [Int.emod_eq_of_lt (by omega) hh, add_zero]
    · have hh : (z.2 + -(m : ℤ)) % m = z.2 % m := by rw [← sub_eq_add_neg]; simp
      rw [← hh,Int.emod_eq_of_lt (by omega) (by omega)]
end

theorem shC_inj (a : Site) (j : ℤ) : Function.Injective (shC a j) := by
  intro x y h
  exact Prod.ext ((tr a).injective (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))

theorem diam_sh (a : Site) (j : ℤ) (X : Finset Cell) : cdiam (shiftCells a j X) = cdiam X := by
  unfold cdiam shiftCells; rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun z _ => ?_
  simp only [Function.comp]; rw [Finset.sup_image]
  exact Finset.sup_congr rfl fun z' _ => by simp [cdist]

theorem kap_sh (m : ℕ) (a : Site) (j : ℤ) (z : Cell) (X : Finset Cell) :
    kap m m {shC a j z} (shiftCells a j X) = kap m m {z} X := by
  unfold kap
  rw [diam_sh]
  simp only [show shiftCells a j X = X.image (shC a j) from rfl, Finset.image_nonempty]
  rw [← Finset.image_singleton (f := shC a j),← Finset.image_inter _ _ (shC_inj a j),Finset.card_image_of_injective _ (shC_inj a j),Finset.card_image_of_injective _ (shC_inj a j)]

/-- Distribution of the torus potential over individual cell representatives. -/
theorem phi_t_sum {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) {m : ℕ} (hm : 0 < m) (y : Site × ℝ)
    (w : Word) (base : List Timed) :
    FHG.PhiT Φ m m w base [] =
      ∑ z ∈ fund m y, FH.R4.TT Φ m m {redC m z} (FHG.liftH m m w base) := by
  rw [PhiT_TT, sum_redC hm y (fun z => FH.R4.TT Φ m m {z} (FHG.liftH m m w base))]
  generalize FHG.tcells m m = U
  induction U using Finset.induction_on with
  | empty => simp [FH.R4.TT,kap]
  | @insert z U h ih =>
    rw [Finset.sum_insert h,← Finset.singleton_union,TT_union hΦ _ _ (Finset.disjoint_singleton_left.2 h),ih]
end FH.DT
#print axioms FH.DT.phi_t_sum
