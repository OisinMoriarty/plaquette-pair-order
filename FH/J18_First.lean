/- First moments from the doubled-field and insertion upper bounds. -/
import FH.J18_Scope
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J18
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J14 (Sample)
variable {H : ℝ}

def coef (C U H : ℝ) := (U+H+C+1)

lemma Scope.add_bound (s : Scope P₀ c S Q a b lam C U H)
    {L : ℝ} (hu : 0 ≤ L) :
    J18.mass S Q a H + J18.mass S Q a L ≤
      er (Real.exp (coef C L H * scale a Q)) * Zfree S b .open_ Q lam := by
  refine le_trans ?_ (mul_le_mul_left' s.mass _)
  have a0 : 1 ≤ scale a Q := s.low
  have h := s.h
  have m : 0 ≤ scale a Q := zero_le_one.trans a0
  unfold J18.mass
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  let M := S.P.p*Q.vol + (L+H)*scale a Q
  refine le_trans (b := Real.exp M + Real.exp M) (add_le_add
    (Real.exp_le_exp.mpr (by unfold M; linarith [mul_nonneg hu m]))
    (Real.exp_le_exp.mpr (by unfold M; linarith [mul_nonneg h m]))) ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold coef M; unfold scale at a0 ⊢
  linarith

lemma Scope.mean (s : Scope P₀ c S Q a b lam C U H)
    (g : List Ev → ℝ) {L : ℝ} (h : 0 ≤ L)
    (mg : hist S 0 Q lam (fun ℓ => er (Real.exp (g ℓ/2))) ≤ J18.mass S Q a L) :
    hist S b Q lam (fun ℓ => er (g ℓ)) ≤
      er (8 * coef C L H * scale a Q) * Zfree S b .open_ Q lam := by
  obtain ⟨Φ,sup⟩ := s.rep
  have z : 1 ≤ coef C L H := by
    unfold coef;linarith [s.h,s.price]
  have a₀ : 1 ≤ scale a Q := s.low
  have x : 1 ≤ coef C L H * scale a Q := one_le_mul_of_one_le_of_one_le z a₀
  have mul : (8:ℝ) * coef C L H * scale a Q = 2 * (4*coef C L H * scale a Q) := by ring
  rw [mul]
  refine J14.exp_to_first sup (t := 1/4) (by linarith) (by linarith) g ?_
  have p := half sup b Q lam (fun ℓ => 1/4 * g ℓ)
  simp only [show ∀ ℓ, (2:ℝ) * (1/4 * g ℓ) = g ℓ/2 by intro; ring] at p
  rw [show (1/4:ℝ)*(4*coef C L H*scale a Q) = coef C L H*scale a Q by ring]
  exact p.trans ((add_le_add s.dbl mg).trans (s.add_bound h))

end FH.J18
#print axioms FH.J18.Scope.mean
