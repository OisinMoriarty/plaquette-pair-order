/-
  The normalized moment input and its fixed rectangular consequence at every scale.
-/
import FH.SH_QCharge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

structure Quotes (μ : Mean) (H : Observer) (S : Finset Pos) (r α ε C A B σ : ℝ) : Prop where
  tilts : Strong α ε
  price : 0 ≤ C
  pos : 0 < σ
  upper : σ ≤ 1
  base : 1 ≤ A
  size : (S.card:ℝ) ≤ B
  costs : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 256*n ∧
    ∀ i, H.Tests μ i α (C*(n:ℝ)^σ) (Patch.rate A B σ n) t

theorem Quotes.current (h : Quotes μ H S r α ε C A B σ) (o : Fin 3)
    (hn : 0 < n) (hr : (n:ℝ) ≤ 2*r)
    (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n) :
    Energy μ S (fun fl p => H.J o (brick p d a b hb) fl) (8*(n:ℝ)^3)
      (n^3 * Patch.rate (factor C ε*A) (factor C ε*B) σ n) := by
  intro x
  obtain ⟨t,ht,hw,hp⟩ := h.costs n hn hr
  have hA := zero_le_one.trans h.base
  have hB := (Nat.cast_nonneg _).trans h.size
  have hC := h.price
  have hl : 0 ≤ Patch.rate A B σ n := by unfold Patch.rate;positivity
  have hk : 0 ≤ per C σ n := by unfold per;positivity
  exact (every_color (hp o) h.tilts hn hl hk hb hd ha hu
    (per_le h.pos.le hC hn ht hw hb hd ha hu) S x).cost
      (per_total h.pos.le hC h.tilts.pos hn h.base h.size)

#print axioms Quotes.current
end FH.QG.SH.MF.Tr
