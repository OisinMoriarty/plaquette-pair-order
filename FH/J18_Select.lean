/- Select the endpoints of the charged gaps. Overlapping pairs
   can share an endpoint. An endpoint has price at most E/2. -/
import FH.J17_Coupon
import FH.HX_WQ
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

def fee (E g : ℝ) := logp (Real.exp (-E) / g)
def billG (E : ℝ) (ℓ : List Ev) := gs (fee E) (ℓ.map Prod.fst)

lemma fee_nn (E g : ℝ) : 0 ≤ fee E g := le_max_left _ _

lemma short {E g : ℝ} (h : fee E g ≠ 0) : fee E g + E ≤ fee 0 g := by
  have u : g ≠ 0 := by intro e;apply h;simp [e,fee,logp]
  have z : 0 < fee E g := lt_of_le_of_ne (fee_nn _ _) (Ne.symm h)
  unfold fee logp at *
  rw [max_eq_right ((lt_max_iff.mp z).resolve_left (lt_irrefl _)).le,
    Real.log_div (Real.exp_ne_zero _) u,Real.log_exp]
  refine le_max_of_le_right ?_
  rw [Real.log_div (Real.exp_ne_zero _) u,Real.log_exp]
  linarith

lemma head_extra (E : ℝ) (y : Ev) (L : List Ev) : billG E L ≤ billG E (y :: L) := by
  rw [billG,billG,List.map_cons,gs_cons]
  exact le_add_of_nonneg_left (by cases L;exact le_rfl;exact fee_nn _ _)

lemma first {y : Ev} {L K : List Ev} (h : K.Sublist (y :: L)) :
    ∃ W, W.Sublist L ∧ (W.length:ℝ) ≤ K.length ∧ billG 0 K ≤ billG 0 (y :: W) := by
  cases h with
  | cons _ h => exact ⟨_,h,le_rfl,head_extra _ _ _⟩
  | cons₂ _ h => exact ⟨_,h,by simp,le_rfl⟩

lemma bill_step (E : ℝ) (x y : Ev) (L : List Ev) :
    billG E (x :: y :: L) = fee E (y.1 - x.1) + billG E (y :: L) := by
  rw [billG,billG,List.map_cons,List.map_cons,gs]

lemma select {E : ℝ} (hE : 0 ≤ E) (ℓ : List Ev) :
    ∃ K, K.Sublist ℓ ∧ billG E ℓ + K.length * E/2 ≤ billG 0 K := by
  induction ℓ with
  | nil => exact ⟨[],List.Sublist.refl _,by simp [billG,gs]⟩
  | cons x ℓ ih =>
    cases ℓ with
    | nil => exact ⟨[],by simp,by simp [billG,gs]⟩
    | cons y L =>
      obtain ⟨K,h,p⟩ := ih
      rw [bill_step]
      by_cases a : fee E (y.1-x.1) = 0
      · exact ⟨K,h.cons x,by rw [a,zero_add];exact p⟩
      obtain ⟨W,d,l,u⟩ := first h
      refine ⟨x :: y :: W,(d.cons₂ _).cons₂ _,?_⟩
      rw [bill_step,List.length_cons,List.length_cons]
      push_cast
      linarith [short a,mul_le_mul_of_nonneg_right l hE]

end FH.J18
#print axioms FH.J18.select
