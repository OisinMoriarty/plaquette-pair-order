/- The free tilted gap estimate uniform in the parent exterior. -/
import FH.J18_First
import FH.J18_Uniform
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

def Paid (P : Params) (d : ℝ) :=
  price ((P.τ/2*Real.exp 23)*d^3) d (d^(4*P.σ)) ≤ 1/2

lemma Scope.paid (s : Scope P₀ c S Q a b lam C U H) (p : Paid P₀ Q.s) :
    price (FH.DT.Charge.rate S.P Q.L1) Q.L1 (Q.s^(4*S.P.σ)) ≤ 1/2 := by
  rw [s.ok.same.σ]
  refine le_trans ?_ (show price ((P₀.τ/2*Real.exp 23)*Q.s^3) Q.s (Q.s^(4*P₀.σ)) ≤ 1/2 from p)
  have q := rate_bd S.P s.mpos
  rw [s.ok.same.τ,s.cube.s1] at q
  rw [s.cube.s1]
  have u := s.size
  unfold price;gcongr

def penalty (P : Params) (d : ℝ) (ℓ : List Ev) := billG (d^(4*P.σ)) ℓ

lemma Scope.gap (s : Scope P₀ c S Q a b lam C U H) (p : Paid P₀ Q.s) :
    hist S b Q lam (fun ℓ => er (penalty S.P Q.s ℓ)) ≤
      er (8 * coef C (U+2) H * scale a Q) * Zfree S b .open_ Q lam := by
  obtain ⟨Φ,sup,k⟩ := s.ins
  have h := s.u
  refine s.mean _ (L:=U+2) (by positivity) ?_
  have t := s.size
  let E := Q.s^(4*S.P.σ)
  have z := mark_cube sup s.mpos s.cube s.cube.s1 k s.wall (toll_meas E)
    (reveal (by unfold E; positivity : 0 ≤ E) _)
  refine z.trans ((mul_le_mul_left' (bill_est s.mpos (rate_pos _ _).le (s.paid p)) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr s.cost)

end FH.J18
#print axioms FH.J18.Scope.gap
