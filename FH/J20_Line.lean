/- A hot cell can contribute only if one of its two possible bond
   orientations hits the translated plane. -/
import FH.J20_Sum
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

open FH.J12 (Draw Room)
open FH.J15 (near)

def line (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) (z : CellT) :=
  near Q k cp o i (.move z.1 true .e .e .e .e) ∨
  near Q k cp o i (.move z.1 false .e .e .e .e)

lemma line_near {i : Draw Q.s k cp} {e : Ev}
    (h : near Q k cp o i e.2) : line Q k cp o i (key e) := by
  rcases e with ⟨t, _|_⟩
  · rename_i u d a b a' b'
    cases d
    · exact Or.inr h
    · exact Or.inl h
  · exact False.elim h

lemma lines (h : Room Q.s k cp) (o : Site) (z : CellT) :
    (∑ i, HX.Sh.ind (line Q k cp o i z)) ≤
      Fintype.card (Draw Q.s k cp) * er (2 * J15.price k cp/Q.s) := by
  refine le_trans ?_ ((add_le_add
    (J15.hits h o (.move z.1 true .e .e .e .e))
    (J15.hits h o (.move z.1 false .e .e .e .e))).trans_eq ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases p : line Q k cp o i z
    · rw [ind_t p]
      rcases p with p|p
      · rw [ind_t p];exact le_self_add
      · rw [ind_t p];exact le_add_self
    · rw [ind_f p];exact zero_le _
  · rw [← mul_add,← ENNReal.ofReal_add,← add_div,← two_mul]
    all_goals have := h.1;unfold J15.price;positivity

def offered (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp)
    (ℓ : List Ev) :=
  ∑ z ∈ cells Q.L1, HX.Sh.ind (line Q k cp o i z) * er (DT.Charge.fee P Q.L1 (nocc Q.L1 z ℓ))

def seen (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp)
    (ℓ : List Ev) :=
  wsum ℓ fun e => tick (near Q k cp o i e.2 ∧ hot P Q.L1 ℓ e)

lemma seen_nn (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp)
    (ℓ : List Ev) : 0 ≤ seen P Q k cp o i ℓ := by
  rw [← wsum_zero ℓ]
  exact wsum_mono fun _ _ => tick_nn _

lemma offered_meas (P : Params) (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) :
    Meas (offered P Q k cp o i) := by
  intro n e
  unfold offered lst
  simp only [← ms_list]
  exact Finset.measurable_sum _ fun z _ => measurable_const.mul
    (((card_mm (fun n => er (DT.Charge.fee P Q.L1 n))).filt (cls_meas Q.L1 z)) n e)

end FH.J20
#print axioms FH.J20.offered_meas
