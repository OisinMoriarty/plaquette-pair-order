/- Aggregate hot and cool cells. The combinatorial charge needs
   only the open support, with no periodicity of the history. -/
import FH.J20_Cells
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

def hot (P : Params) (m : ℕ) (ℓ : List Ev) (e : Ev) :=
  threshold P m < (nocc m (key e) ℓ:ℝ)

lemma bin {ι : Type} (reg : Valid m ℓ) (thr : 0 ≤ threshold P m)
    (hits : Ev → Prop) (bin : Ev → ι) (i : ι)
    (inj : ∀ e ∈ ℓ, hits e → bin e = i → ∀ f ∈ ℓ, hits f → bin f = i → key f = key e) :
    wsum ℓ (fun e => tick (hits e ∧ ¬ hot P m ℓ e ∧ bin e = i)) ≤ threshold P m := by
  by_cases he : ∃ e ∈ ℓ, hits e ∧ ¬ hot P m ℓ e ∧ bin e = i
  · obtain ⟨e,em,et,en,eb⟩ := he
    refine le_trans ?_ ((sum_le reg (key e)).trans (not_lt.1 en))
    exact wsum_mono fun f fm => tick_mono (fun p => inj e em et eb f fm p.1 p.2.2)
  · refine le_trans (le_of_eq (wsum_none ?_)) thr
    exact fun e em => if_neg (fun eb => he ⟨e,em,eb⟩)

lemma cool {ι : Type} (reg : Valid m ℓ) (thr : 0 ≤ threshold P m)
    (hits : Ev → Prop) (g : Ev → ι) (F : Finset ι) (cover : ∀ e ∈ ℓ, hits e → g e ∈ F)
    (inj : ∀ e ∈ ℓ, hits e → ∀ f ∈ ℓ, hits f → g e = g f → key f = key e) :
    wsum ℓ (fun e => tick (hits e ∧ ¬ hot P m ℓ e)) ≤ F.card * threshold P m := by
  have u := Finset.sum_le_sum (s := F) fun i _ => bin reg thr hits g i
    (fun e em et eb f fm ft fb => inj e em et f fm ft (eb.trans fb.symm))
  rw [wsum_idx,Finset.sum_const,nsmul_eq_mul] at u
  refine (wsum_mono ?_).trans u
  intro e em
  have v : ∀ i ∈ F, 0 ≤ tick (hits e ∧ ¬ hot P m ℓ e ∧ g e = i) := fun i _ => tick_nn _
  by_cases c : hits e
  · exact le_trans (tick_mono (fun a => ⟨a.1,a.2,rfl⟩)) (Finset.single_le_sum v (cover e em c))
  · simp only [tick,c,false_and,if_false,Finset.sum_const_zero,le_refl]

lemma hot_cell (reg : Valid m ℓ) (hr : Real.exp 1 ≤ threshold P m) (i : CellT) :
    wsum ℓ (fun e => tick (key e = i ∧ hot P m ℓ e)) ≤
      DT.Charge.fee P m (nocc m i ℓ) := by
  unfold DT.Charge.fee
  split_ifs with u
  · have r : 1 ≤ Real.log (nocc m i ℓ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by positivity) (hr.trans u.le)
    refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) r)
    exact (wsum_mono (fun _ _ => tick_mono And.left)).trans (sum_le reg i)
  · refine le_of_eq (wsum_none ?_)
    intro e _
    exact if_neg fun ⟨h,k⟩ => u (h ▸ k : threshold P m < (nocc m i ℓ:ℝ))

end FH.J20
#print axioms FH.J20.hot_cell
#print axioms FH.J20.cool
