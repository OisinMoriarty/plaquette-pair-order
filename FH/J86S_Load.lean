/-
H8 summed with an oriented link-cell anchor. The product label set
retains both orientations even on a small torus. Time labels are
members of the given support and are never summed over a free second
copy of the full time circle.
-/
import FH.J86D_Book

open FH.HI
noncomputable section
namespace FH.J86S

variable {L J : ℕ} {α : Type*}

abbrev Edge (L J : ℕ) := Link L × Fin J
def home (z : Edge L J) : J86.Cell L J := (z.1.1,z.2)

variable [NeZero L] (B : J86.Book L J α)

def legs (a : α) : Finset (Edge L J) :=
  Finset.univ.filter fun z => home z ∈ B.X a

theorem mem_legs {a : α} {z : Edge L J} : z ∈ legs B a ↔ home z ∈ B.X a := by
  simp only [legs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem legs_card (a : α) : ((legs B a).card : ℝ) ≤ 16 * B.w a ^ 3 := by
  have hc : (legs B a).card ≤ (B.X a ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun z => (home z,z.1.2)) ?_ ?_
    · intro z hz
      exact Finset.mem_product.mpr ⟨(mem_legs B).mp hz, Finset.mem_univ _⟩
    · rintro ⟨⟨x,i⟩,k⟩ _ ⟨⟨y,j⟩,l⟩ _ he
      simp only [home, Prod.mk.injEq] at he
      exact Prod.ext (Prod.ext he.1.1 he.2) he.1.2
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  linarith only [B.card a]

/-- Charge the support at a distinguished leg of the current term.
The exponent n pays for the other free labels within the support. -/
def load (n : ℕ) (a : α) (v : Edge L J → ℝ) : ℝ :=
  B.w a ^ n * B.mass a * ∑ z ∈ legs B a, v z

theorem load_nonneg {v : Edge L J → ℝ} (hv : ∀ z, 0 ≤ v z) (n : ℕ) (a : α) :
    0 ≤ load B n a v :=
  mul_nonneg (mul_nonneg (pow_nonneg (B.w_nonneg a) n) (B.nonneg a))
    (Finset.sum_nonneg fun z _ => hv z)

variable {B} {n : ℕ} {δ : ℝ}

theorem load_sum (h : B.H8 n δ) {v : Edge L J → ℝ} (hv : ∀ z, 0 ≤ v z)
    (s : Finset α) : ∑ a ∈ s, load B n a v ≤ δ * ∑ z, v z := by
  unfold load legs
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h (home z) s) (hv z))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by rw [ite_mul, zero_mul]

theorem load_summable (h : B.H8 n δ) {v : Edge L J → ℝ} (hv : ∀ z, 0 ≤ v z) :
    Summable (fun a => load B n a v) :=
  summable_of_sum_le (load_nonneg B hv n) (load_sum h hv)

theorem load_tsum (h : B.H8 n δ) {v : Edge L J → ℝ} (hv : ∀ z, 0 ≤ v z) :
    ∑' a, load B n a v ≤ δ * ∑ z, v z :=
  (load_summable h hv).tsum_le_of_sum_le (load_sum h hv)

end FH.J86S
#print axioms FH.J86S.mem_legs
#print axioms FH.J86S.legs_card
#print axioms FH.J86S.load_nonneg
#print axioms FH.J86S.load_sum
#print axioms FH.J86S.load_summable
#print axioms FH.J86S.load_tsum
