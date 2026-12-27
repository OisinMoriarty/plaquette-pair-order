/-
FH.E9_Charge. Uniform absorption on the higher threshold set.
-/
import FH.E9_Level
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

theorem energy_young (p : L2v U P) (q : L4v U P) (h : volume U < ⊤) (t K : ℝ) :
    4*t*K*en U P ≤ 4*t^2*en₄ U P + K^2*volume.real U := by
  have i : IntegrableOn (fun _ => K^2) U := integrableOn_const h.ne
  have a := integral_mono (p.isq.const_mul (4*t*K))
    ((q.int.const_mul (4*t^2)).add i) (fun y => by
      change 4*t*K*sq (P y) ≤ 4*t^2*sq (P y)^2+K^2
      linarith only [sq_nonneg (2*t*sq (P y)-K)])
  rw [integral_const_mul,integral_add' (q.int.const_mul _) i,integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_comm (volume.real _)] at a
  exact a

def toll (C : ℝ) := 1+(512*C)^2*4096
def step₄ (C : ℝ) := 4*toll C
def decay (C : ℝ) := 1-(step₄ C)⁻¹

theorem toll_one (C : ℝ) : 1 ≤ toll C :=
  le_add_of_nonneg_right (by positivity)
theorem toll_pos (C : ℝ) : 0 < toll C := zero_lt_one.trans_le (toll_one _)
theorem step₄_gt (C : ℝ) : 1 < step₄ C := by unfold step₄;linarith only [toll_one C]
theorem decay_pos (C : ℝ) : 0 < decay C :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (step₄_gt C))
theorem decay_lt (C : ℝ) : decay C < 1 :=
  sub_lt_self _ (by have := step₄_gt C;positivity)

theorem Level.price (h : Level U P C K) : (512*C*K)^2 * volume.real U ≤ toll C * en₄ U P := by
  have a := mul_le_mul_of_nonneg_left h.vol (sq_nonneg (512*C))
  unfold toll
  linarith only [a,en₄_nn U P]

theorem Level.high (h : Level U P C (step₄ C*K)) :
    (512*C*K)*en U P ≤ en₄ U P/2 := by
  have a := energy_young h.first h.second h.fin (1/4) (512*C*K)
  have t := toll_pos C
  have e : (512*C*K)^2 * volume.real U ≤ en₄ U P/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*(toll C)^2 by positivity)
    have q := h.price
    unfold step₄ at q
    have b : toll C ≤ 4*(toll C)^2 := by nlinarith only [toll_one C]
    linarith only [q,mul_le_mul_of_nonneg_right b (en₄_nn U P)]
  linarith only [a,e]

#print axioms Level.high
end FHE.Interior
