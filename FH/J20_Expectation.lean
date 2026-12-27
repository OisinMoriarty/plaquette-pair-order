/- Exponential and first moment of the crowded-cell sum, including
   cells at the outer seam, under the actual free tilted law. -/
import FH.J20_Multiset
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J20
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}


lemma exp_charge (s : Scope P₀ c S Q a b lam C U H) (r : Rates S.P Q.L1) :
    hist S 0 Q lam (fun ℓ => er (Real.exp (price S.P Q.L1 ℓ/4))) ≤
      J18.mass S Q a (U+10) := by
  obtain ⟨Φ,sup,k⟩ := s.ins
  have t := mark_cube sup s.mpos s.cube s.cube.s1 k s.wall (prizes_mm S.P Q.L1)
    (witness S.P Q.L1 Q)
  refine t.trans ((mul_le_mul_left' ((bill_value S.P _).trans
    ((value_bound S.P _).trans (gen_bound r s.mpos s.ok.exp.σpos))) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,J17.cost,s.cube.s1,J18.mass]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [s.toSample.vol]
  linarith [s.small,mul_le_mul_of_nonneg_left s.small s.u]

lemma mean (s : Scope P₀ c S Q a b lam C U H) (r : Rates S.P Q.L1) :
    hist S b Q lam (fun ℓ => er (price S.P Q.L1 ℓ)) ≤
      er (16 * coef C (U+10) H * scale a Q) * Zfree S b .open_ Q lam := by
  have p := s.u
  have mg := s.mean (fun ℓ => price S.P Q.L1 ℓ / 2) (L := U+10) (by positivity)
    (by simp only [show ∀ x : ℝ, x/2/2 = x/4 by intro; ring];exact exp_charge s r)
  have e (x : ℝ) : er x = er 2 * er (x/2) := by
    rw [← ENNReal.ofReal_mul (by norm_num),show (2:ℝ)*(x/2) = x by ring]
  simp_rw [show ∀ ℓ : List Ev, er (price S.P Q.L1 ℓ) = _ from fun ℓ => e _]
  rw [J11.hist_mul ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' mg (er 2)).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

end FH.J20
#print axioms FH.J20.mean
