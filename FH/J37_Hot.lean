import FH.J36_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J37
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

open FH.J35 (mass bill base cold tariff Op)
open FH.J21 (extra_nn)
open FH.J20 (seen offered)
variable {p : Box × Tile} {ρ μ : ℝ}

open FH.J36 (spill)
variable {Z K : ℝ}


lemma hot (R : Run A P₀ c) (j k : ℕ) (X : ℝ) :
    ∀ᶠ n in atTop, let Q := Qj (R.D n) j; let S := R.S n
      Exact Q → DT.Charge.Rates S.P Q.L1 ∧ Real.exp 1 ≤ threshold S.P Q.L1 ∧
        spill P₀ X Q.s k ≤ 1/64 * tol S.P := by
  have v : 0 < tol P₀ := by
    unfold tol
    rw [← (R.ok 0).same.h₀]
    exact div_pos (R.ok 0).d1.h0pos (by norm_num)
  filter_upwards [J21.side R j k (4*X/tol P₀)] with n p
  intro Q S q
  obtain ⟨rates,hr,_,h⟩ := p q
  refine ⟨rates,hr,?_⟩
  have eq : tol S.P = tol P₀ := by unfold tol S; rw [(R.ok n).same.h₀]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ v] at h
  rw [eq,spill]
  unfold Q
  linarith

end FH.J37
#print axioms FH.J37.hot
