/-
FH.E9_Shrink. Loss of a fixed fraction of the fourth moment between adjacent levels.
-/
import FH.E9_Charge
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

theorem Level.low (h : Level U P C K) (w : W ⊆ U) :
    (512*C*K)* en W P ≤ toll C*en₄ W P + en₄ U P/4 := by
  have m := measure_mono (μ:=volume) w
  have a := energy_young (h.first.mono w) (h.second.mono w) (m.trans_lt h.fin)
    (toll C) (512*C*K)
  have r := (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h.fin.ne m)
    (sq_nonneg (512*C*K))).trans h.price
  change (512*C*K)^2*volume.real W ≤ _ at r
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<4) (toll_pos C))
  linarith only [a,r]

theorem shrink (z : Level U P C K) (j : Level W P C (step₄ C * K)) (h : W ⊆ U) :
    en₄ W P ≤ decay C * en₄ U P := by
  have a : en U P = en (U \ W) P + en W P := set_split z.first.isq j.meas h
  have b : en₄ U P = en₄ (U \ W) P + en₄ W P := set_split z.second.int j.meas h
  have k : en₄ U P ≤ step₄ C * en₄ (U \ W) P := by
    have l := z.charge
    rw [a,mul_add] at l
    unfold step₄
    linarith only [l,z.low (show U \ W ⊆ U from fun _ h => h.1),j.high,z.second.mass h]
  rw [←inv_mul_le_iff₀ (zero_lt_one.trans (step₄_gt C))] at k
  rw [decay,sub_mul,one_mul]
  linarith only [k,b]

def stops (o : Fin N → V) (P : V → V) (R K : ℝ) (hs : 0 < s) :=
  cubes o (fun i => 2*chosen P R (o i) K hs) Finset.univ

theorem stops_mono (o : Fin N → V) (P : V → V) (R : ℝ) (hs : 0 < s)
    (k : 0 ≤ a₁) (a : a₁ ≤ a₂) :
    stops o P R a₂ hs ⊆ stops o P R a₁ hs :=
  cubes_mono (fun _ => mul_le_mul_of_nonneg_left (chosen_dec _ _ _ _ k a) two_pos.le)
    (Finset.Subset.refl _) o

theorem stops_level (b : Bounds R x C P) (c : ∀ i, dist (o i) x ≤ R/8)
    (hs : 0 < s) (hk : 0 ≤ K) (a : threshold C R x P ≤ K)
    (g : ∀ i, high P R (o i) K (3*s)) :
    Level (stops o P R K hs) P C K ∧ stops o P R K hs ⊆ Qs (R/2) x :=
  level b c hk (fun i => selected_radius b (c i) hs a (g i))

#print axioms shrink
#print axioms stops_level
end FHE.Interior
