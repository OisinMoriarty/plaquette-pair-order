/- Pay a log singularity by the one-step ordered time integral. -/
import FH.J18_Select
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
open FH.J10 FH.J9 FH.J17 FHGR FH.HX.Ex
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def toll (E : ℝ) (n : ℕ) (ts : Fin n → ℝ) (_ev : Fin n → FreeEvent) :=
  er (Real.exp (-E/4))^n * Gg 1 0 ts

lemma toll_meas (E : ℝ) (n : ℕ) (ev : Fin n → FreeEvent) :
    Measurable fun ts => toll E n ts ev :=
  measurable_const.mul ((Gg_meas _ n).comp (measurable_const.prodMk measurable_id))

lemma reveal {E : ℝ} (h : 0 ≤ E) (Q : Box) :
    Witness Q (fun ℓ => er (Real.exp (billG E ℓ/2))) (toll E) := by
  intro ℓ s _
  obtain ⟨L,l,hL⟩ := select h ℓ
  obtain ⟨n,t,e,u,p⟩ := srt_get L (s.sublist l)
  refine ⟨n,t,e,u,by rw [p] at l; exact l,?_⟩
  rw [p,List.length_ofFn,billG,billG,List.map_ofFn] at hL
  change billG E ℓ + (n:ℝ)*E/2 ≤ gs (fee 0) (List.ofFn t) at hL
  rw [toll,Gg_def,← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_nat_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,gs_cons]
  have nn : 0 ≤ nx (fun g => logp (1/g)) 0 (List.ofFn t) := by
    cases List.ofFn t with
    | nil => exact le_rfl
    | cons => exact le_max_left _ _
  rw [show fee 0 = fun g => logp (1/g) by funext g;simp [fee]] at hL
  linarith

end FH.J18
#print axioms FH.J18.reveal
