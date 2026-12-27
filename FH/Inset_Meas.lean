/-
The canonical representative is measurable. On each discrete history
fibre the visibility choices are a finite measurable partition.
-/
import FH.Inset_Rep
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Inset
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.RiskH.General Classical
variable {X Y : Finset (RC d J)} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

omit [NeZero d] in
theorem chunk_m {α : Type} [MeasurableSpace α] {t : α → ℝ} (ht : Measurable t)
    (l : List (Ac d)) : Lm fun s => l.map fun a => (t s,a) := by
  refine ⟨l.length,fun _ => t,fun i => l.get i,fun _ => ht,?_⟩
  intro s
  dsimp only
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

theorem rows_m (c : Nm d) (v : Fin c.1 → Bool) : Lm (rows c v) := by
  unfold rows
  generalize List.finRange c.1 = l
  induction l with
  | nil => exact Lm.const []
  | cons i l ih =>
    exact Lm.app (chunk_m (measurable_pi_apply i) (chunk (c.2.2 i) (v i))) ih

theorem seen_m (X : Finset (RC d J)) (a : Ac d) : MeasurableSet {t | seen X t a} := by
  cases a with
  | inl e => exact Touch.ms X e
  | inr _ => exact MeasurableSet.const _

theorem flags_m (X : Finset (RC d J)) (c : Nm d) : Measurable (flags X c) := by
  refine measurable_pi_lambda _ fun i => PD.dec_m ?_
  have h : Measurable fun t : Fin c.1 → ℝ => t i := measurable_pi_apply i
  exact h (seen_m X _)

theorem raw_m (X : Finset (RC d J)) : Measurable (raw X) := by
  refine hs_meas fun c => ?_
  exact pat (flags_m X c) (F:=fun v ts => mkH c.2.1 (skt (rows c v ts)))
    fun v => (rows_m c v).skt _

theorem rep_m (X : Finset (RC d J)) : Measurable (rep X) :=
  (show Measurable fun ω : HB d J => raw X ω.1 from
    (raw_m X).comp measurable_subtype_coe).subtype_mk

end FH.RiskH.Inset
#print axioms FH.RiskH.Inset.rep_m
