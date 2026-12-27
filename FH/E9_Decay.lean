/-
FH.E9_Decay. Geometric descent over a finite ladder of threshold sets.
-/
import FH.E9_Shrink
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

theorem high_mono (h : high P R y a₂ s) (hs : 0 ≤ s) (u : 0 ≤ a₁) (v : a₁ ≤ a₂) :
    high P R y a₁ s :=
  ⟨h.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u v 2)
    (by positivity)) h.2⟩

theorem stop_decay (b : Bounds R x C P) (c : ∀ i, dist (o i) x ≤ R/8)
    (hs : 0 < s) (hk : 0 ≤ K) (a : threshold C R x P ≤ K)
    (g : ∀ i, high P R (o i) (step₄ C ^ n * K) (3*s)) :
    en₄ (stops o P R (step₄ C ^ n * K) hs) P ≤
      decay C ^ n * en₄ (Qs (R/2) x) P := by
  have z := step₄_gt C
  induction n with
  | zero =>
    rw [pow_zero,one_mul] at g
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact (b.second.mono (box_sub (half_le_self b.pos.le) x)).mass
      (stops_level b c hs hk a g).2
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z.le (Nat.le_succ n)) hk
    have p : K ≤ step₄ C ^ n*K := le_mul_of_one_le_left hk (one_le_pow₀ z.le)
    have f := fun i => high_mono (g i) (by positivity) (hk.trans p) h
    have q := (stops_level b c hs (hk.trans p) (a.trans p) f).1
    have r := (stops_level b c hs ((hk.trans p).trans h) ((a.trans p).trans h) g).1
    have u := stops_mono o P R hs (hk.trans p) h
    rw [pow_succ',mul_assoc] at u r
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (shrink q r u).trans (mul_le_mul_of_nonneg_left (ih f) (decay_pos C).le)

theorem Packed.place (w : Packed x R s o P D₀) (hs : 0 < s)
    (m : L4v (stops o P R K hs) P) (d : 0 ≤ D₀) :
    N * en (Qs s x) P ^ 2 ≤ D₀ * s^3 * en₄ (stops o P R K hs) P := by
  have a : cubes o (fun _ => 3*s) Finset.univ ⊆ stops o P R K hs :=
    cubes_mono (fun i => by linarith only [chosen_start P R (o i) K hs,hs])
      (Finset.Subset.refl _) o
  have e := disjoint_le m.int (fourth_pos P) (fun _ _ _ _ h => w.apart _ _ h) a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ D₀*s^3))
  rw [Finset.mul_sum]
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => w.lower i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using g

#print axioms stop_decay
#print axioms Packed.place
end FHE.Interior
