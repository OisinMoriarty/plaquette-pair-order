/-
Projection of cover cells and the canonical representative of each base cell.
-/
import FH.CY_VPath
import FH.CN_Can
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

def reduceCell (d J : ℕ) [NeZero d] [NeZero J] (z : Cell) : Pl d × Fin J :=
  (tp d z.1,tj J z.2)

def centerCell (u : Pl d × Fin J) : Cell :=
  (((u.1.1:ℕ),(u.1.2:ℕ)),(u.2:ℕ))

def projection (d J : ℕ) [NeZero d] [NeZero J] (X : Finset Cell) :=
  X.image (reduceCell d J)

def Tiny (d J : ℕ) (X : Finset Cell) : Prop := X.Nonempty ∧ 4 * cdiam X < min d J

def Tight (d J : ℕ) [NeZero d] [NeZero J] (T : Finset (Pl d × Fin J)) : Prop :=
  ∃ X, Tiny d J X ∧ projection d J X = T

omit [NeZero d] [NeZero J] in
theorem in_center (v : Pl d × Fin J) : centerCell v ∈ tcells d J :=
  Finset.mem_product.mpr ⟨dom_mem v.1,Finset.mem_Ico.mpr ⟨by simp [centerCell],
    by simpa only [centerCell,Nat.cast_lt] using v.2.isLt⟩⟩

theorem center_reduced (v : Pl d × Fin J) : reduceCell d J (centerCell v) = v := by
  refine Prod.ext (tp_val v.1) (Fin.ext ?_)
  simp only [reduceCell,centerCell,PA.tj]
  rw [Int.emod_eq_of_lt (by simp) (by exact_mod_cast v.2.isLt)]
  simp

theorem restored (hz : z ∈ tcells d J) : centerCell (reduceCell d J z) = z := by
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩ := (FH.R4.mem_tc z).mp hz
  obtain ⟨ha,hb⟩ := FH.SY.tp_v (x:=z.1) h₁ h₂ h₃ h₄
  exact Prod.ext (Prod.ext ha hb) (FH.SY.tj_v h₅ h₆)

theorem time_mod {m n : ℤ} :
    tj J m = tj J n ↔ (J:ℤ) ∣ n-m := by
  have hj : (J:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne J
  rw [Fin.ext_iff]
  change (m%(J:ℤ)).toNat = (n%(J:ℤ)).toNat ↔ _
  constructor
  · intro h
    have he : m % (J:ℤ) = n % (J:ℤ) := by
      have := Int.emod_nonneg m hj
      have := Int.emod_nonneg n hj
      omega
    exact Int.ModEq.dvd he
  intro h
  have he : m % (J:ℤ) = n % (J:ℤ) := Int.modEq_of_dvd h
  rw [he]

theorem cell_mod :
    reduceCell d J x = reduceCell d J y ↔
      ((d:ℤ) ∣ y.1.1-x.1.1 ∧ (d:ℤ) ∣ y.1.2-x.1.2) ∧ (J:ℤ) ∣ y.2-x.2 := by
  rw [reduceCell,reduceCell,Prod.mk.injEq,FH.RiskH.Bridge.tp_red,FH.R4.red_iff,time_mod]

#print axioms cell_mod
end FH.CY.GT
