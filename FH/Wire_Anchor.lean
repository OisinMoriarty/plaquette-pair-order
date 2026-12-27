/-
Each jump belongs to exactly one right-closed slab, and the anchor agrees
with the one used by the primitive unless a floor convention meets an
integer event. For this calculation it suffices that any such mismatch
changes neither failed particle count nor failed swap bit.
-/
import FH.Wire_Temporal
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

def slot (j : Fin J) (t : ℝ) := (j:ℕ) < t ∧ t ≤ (j:ℕ)+1

omit [NeZero J] in
theorem slot_unique (t : Time J) : ∃! j : Fin J, slot j t.1 := by
  have hlo : 0 < ⌈t.1⌉ := Int.ceil_pos.mpr t.2.1
  have hhi : ⌈t.1⌉ ≤ J := Int.ceil_le.mpr (by exact_mod_cast t.2.2.le)
  let j : Fin J := ⟨(⌈t.1⌉-1).toNat,by omega⟩
  have he : ((j:ℕ):ℤ) + 1 = ⌈t.1⌉ := by dsimp [j];omega
  have he' : ((j:ℕ):ℝ)+1 = (⌈t.1⌉:ℝ) := by exact_mod_cast he
  have hk := Int.ceil_lt_add_one t.1
  have ht := Int.le_ceil t.1
  refine ⟨j,⟨by linarith,by linarith⟩,?_⟩
  intro i hi
  have hi' : ⌈t.1⌉ = ((i:ℕ):ℤ)+1 := by
    rw [Int.ceil_eq_iff];push_cast;constructor <;> linarith [hi.1,hi.2]
  exact Fin.ext (by omega)

def afterLevel (χ : Bool) (j : Fin J) : Fin J :=
  if χ then tj J ((j:ℕ)+1) else j

namespace Batch
variable (B : Batch b ε hor d J)

def Regular : Prop := ∀ k : B.I, ∀ n : ℕ, B.ω.2 k = n → B.χ = false →
  ∀ x : Sl d, B.gap k x = 0

omit [NeZero J] in
theorem upper (hc : B.χ = true) : B.Regular :=
  fun _ _ _ hf => (Bool.false_ne_true (hf.symm.trans hc)).elim

omit [NeZero J] in
theorem ordinary_times (hc : ∀ k : B.I, ∀ n : ℕ, B.ω.2 k ≠ n) : B.Regular :=
  fun k n he => (hc k n he).elim

theorem level_eq (h : B.Regular) (k : B.I) (x : Sl d)
    {j : Fin J} (ht : slot j (B.ω.2 k)) :
    atV (.ps x (B.lev k) : MkB d J) (B.gap k x) =
      atV (.ps x (afterLevel B.χ j)) (B.gap k x) := by
  cases hc : B.χ
  · rcases lt_or_eq_of_le ht.2 with ht'|he
    · have hf : ⌊B.ω.2 k⌋ = ((j:ℕ):ℤ) := by
        rw [Int.floor_eq_iff];push_cast;exact ⟨ht.1.le,ht'⟩
      simp [lev,lvl,hc,hf,tj_id,afterLevel]
    · have hh := h k ((j:ℕ)+1) (by push_cast;exact he) hc x
      rw [hh,map_zero,map_zero]
  · have hf : ⌈B.ω.2 k⌉ = ((j:ℕ):ℤ)+1 := by
      rw [Int.ceil_eq_iff];push_cast;constructor <;> linarith [ht.1,ht.2]
    simp [lev,lvl,hc,hf,afterLevel]

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.level_eq

