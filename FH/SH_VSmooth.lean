/-
  Cell balances for smooth zero-trace fields, from their six face
  integrals. These use the same face indices as FHE.RT.
-/
import FH.SH_VZero
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


abbrev Table := Fin 3 → (Fin 3 → ℕ) → ℝ
abbrev Index := Fin 3 → ℕ
def signed (n : ℕ) (φ : Table) (F : FHE.Face) (q : Fin 2 → ℕ) : ℝ :=
  sg F.2 * φ F.1 (Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then 2^n else 0) q)
def balanced (n : ℕ) (φ : Table) : Prop :=
  ∀ k : Index, (∀ j, k j < 2^n) → ∑ i, (φ i (up k i) - φ i k) = 0
def normal (n : ℕ) (l : Flux) (φ : Table) : Prop :=
  ∀ F q, (∀ j, q j < 2^n) → signed n φ F q = 4^n * lx l n F (q 0) (q 1)
def sample (n : ℕ) (U : V → V) : Table := fun i k =>
  4^n * fi (fun x => U x i) n i ((k i : ℝ) / 2^n) (fun j => k (i.succAbove j))

theorem sample_diff {n : ℕ} {U : V → V} (h : SmoothZero U) (k : Index) (i : Fin 3) :
    sample n U i (up k i) - sample n U i k =
    4^n * ∫ x in oc n k, grad (fun y => U y i) x i := by
  have sub := cell_ibp (h.sm i) n k i 1 0
  simp only [zero_mul, add_zero, one_mul, sub_zero] at sub
  have hu : (fun j : Fin 2 => up k i (i.succAbove j)) =
      fun j => k (i.succAbove j) := funext fun j =>
    up_ne _ (Fin.succAbove_ne i j)
  unfold sample
  rw [hu,up_self,Nat.cast_add,Nat.cast_one,sub,mul_sub]

theorem sample_bal {n : ℕ} {U : V → V} (h : SmoothZero U) :
    balanced n (sample n U) := by
  intro k _
  have hi : ∀ i, IntegrableOn (fun x => grad (fun y => U y i) x i) (oc n k) :=
    fun i => (int_hc (grad_cont (h.sm i) i) n k).mono_set fun x hx j => ⟨(hx j).1.le,(hx j).2⟩
  simp_rw [sample_diff h, ← Finset.mul_sum]
  rw [← integral_finset_sum _ fun i _ => hi i]
  simp_rw [h.div]
  simp

theorem sample_bd {n : ℕ} {U : V → V} (h : SmoothZero U) (F : FHE.Face) (q : Fin 2 → ℕ) :
    signed n (sample n U) F q = 0 := by
  unfold signed sample
  suffices ∀ p : P2,
      U (Fin.insertNth (α := fun _ => ℝ) F.1
        (((Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then 2^n else 0) q F.1 : ℕ) : ℝ) / 2^n) p) F.1 = 0 by
    unfold fi
    simp only [this,integral_zero,mul_zero]
  intro p
  rw [h.zero]
  · rfl
  intro hx
  have a := hx F.1
  simp only [Fin.insertNth_apply_same] at a
  cases hb : F.2 <;> simp [hb] at a

#print axioms sample_bal
#print axioms sample_bd
end FH.QG.SH.VF
