/-
One head pays for at most 20 distinct refined cells at the same site.
The five levels include the two possible conventions and integer event times.
-/
import FH.R6_Head
import FH.R6_Bal
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6 Classical
variable {d J : ℕ} [NeZero d] [NeZero J]


def band (z : RC d J) : Finset (RC d J) :=
  ((Finset.Icc (-2:ℤ) 2) ×ˢ (Finset.univ : Finset (Option (Fin 3)))).image fun p =>
    ((z.1.1,tj J ((z.1.2 : ℕ) + p.1)),p.2)

omit [NeZero d] in
theorem band_card (z : RC d J) : (band z).card ≤ 20 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Int.card_Icc,Finset.card_univ,Fintype.card_option,Fintype.card_fin]
  decide

theorem tj_add (J : ℕ) [NeZero J] (i j : ℤ) :
    tj J (((tj J i : Fin J) : ℕ) + j) = tj J (i+j) := by
  apply Fin.ext
  change (((((i % J).toNat : ℕ) : ℤ) + j) % J).toNat = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := NeZero.pos J; omega)),Int.emod_add_emod]
  rfl

theorem tj_id (j : Fin J) : tj J (j:ℕ) = j := by
  apply Fin.ext
  change (((j:ℕ):ℤ) % J).toNat = _
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)]
  simp

omit [NeZero d] in
theorem in_band {x : Pl d} {i j : ℤ} {α β : Option (Fin 3)}
    (h : i - 2 ≤ j) (h' : j ≤ i + 2) :
    ((x,tj J j),β) ∈ band ((x,tj J i),α) := by
  refine Finset.mem_image.mpr ⟨(j-i,β),Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,Finset.mem_univ _⟩,?_⟩
  simp only [tj_add, add_sub_cancel]

omit [NeZero d] in
theorem station (x : Pl d) (j : ℤ) :
    (MkB.ps x (tj J j)).cell = ((x,tj J (j - 1)),some 2) := by
  simp only [MkB.cell,sub_eq_add_neg,tj_add]

omit [NeZero d] in
theorem in_event (x : Pl d) (t : ℝ) {j : ℤ} {β : Option (Fin 3)}
    (hl : ⌊t⌋ - 2 ≤ j) (hu : j ≤ ⌊t⌋ + 1) :
    ((x,tj J j),β) ∈ band (cellR (x,t)) := by
  simp only [cellR]
  split_ifs <;> apply in_band <;> omega

theorem level (χ : Bool) (t : ℝ) : ⌊t⌋ ≤ lvl χ t ∧ lvl χ t ≤ ⌊t⌋ + 1 := by
  cases χ
  · simp [lvl]
  · simp only [lvl,if_true]
    exact ⟨(Int.floor_le_ceil t),Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one _).le)⟩

omit [NeZero d] in
theorem event_self (x : Pl d) (t : ℝ) :
    cellR (x,t) ∈ band (cellR (x,t) : RC d J) := by
  simp only [cellR]
  split_ifs <;> apply in_band <;> omega

omit [NeZero d] in
theorem event_ps (x : Pl d) (t : ℝ) (χ : Bool) :
    (MkB.ps x (tj J (lvl χ t))).cell ∈ band (cellR (x,t)) := by
  rw [station]
  obtain ⟨_,_⟩ := level χ t
  exact in_event x t (by omega) (by omega)

omit [NeZero d] in
theorem event_edge (x : Pl d) (t : ℝ) (χ : Bool) (α : Option (Fin 3)) (δ : ℤ)
    (h : 0 ≤ δ) (h' : δ ≤ 1) :
    ((x,tj J (lvl χ t - δ)),α) ∈ band (cellR (x,t)) := by
  obtain ⟨_,_⟩ := level χ t
  exact in_event x t (by omega) (by omega)

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.band_card
#print axioms FH.RiskH.Prim.event_edge

