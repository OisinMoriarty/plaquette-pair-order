/-
FH.DT_Ker: measurability of the open potential without the boundary terms (`del_tame`), the kernel `kernelNo` as a sum over labelled lists (`no_J`), and its preimage on the torus (`no_rot`). No axioms, no `sorry`.
-/
import FH.DT_Rot
import FH.DT_Cell
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.P
local notation "er" => ENNReal.ofReal
theorem del_summable {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (Q : Box) (h : History) : Summable fun X => open Classical in if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0 := by
  classical
  refine Summable.of_norm_bounded (sel_summable hΦ Q .open_ h).norm fun X => ?_
  by_cases h1 : Q.inside X
  · have s1 : sel Q .open_ X := h1
    by_cases h2 : ∀ z ∈ X, ¬ Q.bsite z.1
    · rw [if_pos ⟨h1, h2⟩, if_pos s1]
    · rw [if_neg fun h => h2 h.2, norm_zero]; exact norm_nonneg _
  · rw [if_neg fun h => h1 h.1, norm_zero]; exact norm_nonneg _
section
variable {X : Type} [MeasurableSpace X]
theorem del_tame {P : Params} {Φ : Potential} (hP : PotOk P Φ) (hΦ : DR.MeasOk Φ) {L : X → List Timed} (h : TameA L) (Q : Box) (w : Word) : Measurable fun x => PhiDel Φ Q ⟨w, L x⟩ := by
  classical
  unfold PhiDel
  have m : ∀ Y, Measurable fun x => if Q.inside Y ∧ ∀ z ∈ Y, ¬ Q.bsite z.1 then Φ Y ⟨w, L x⟩ else 0 := fun Y => by
    split_ifs
    · exact phi_tame hΦ h Y w
    · exact measurable_const
  haveI : (atTop : Filter (Finset (Finset Cell))).IsCountablyGenerated := inferInstance
  exact measurable_of_tendsto_metrizable' atTop (fun S => Finset.measurable_sum S fun Y _ => m Y) (tendsto_pi_nhds.2 fun x => (del_summable hP Q _).hasSum)
end
theorem delw_meas {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) (Q : Box) (w w' : Word) (pres : List Timed) (n : ℕ) (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => weight S.P 0 0 (PhiDel S.Φ Q) Q w w' pres ts ev := by
  classical
  have tA : TameA fun ts : Fin n → ℝ => allActs pres ts ev := ((TameA.const pres).append (TameA.ofFn fun i => ((ev i).units, (ev i).isPin))).chron
  unfold weight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul (tA.occ w (fun v => (count Q.sites v : ℝ)) _ _)).add (del_tame hP hΦ tA Q w))))) measurable_const
  have := (tA.run w (β := Prop) fun o => (∀ i, (ev i).ok Q.sites) ∧ ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = w' x)
  exact measurableSet_setOf.2 this
/-- integrand of `kernelNo` on labelled lists -/
def GN (S : State) (Q : Box) (lam : Record) (N : Set ℝ) (M : Multiset Ev) : ℝ≥0∞ := HX.Sh.ind (∀ z ∈ M, z.1 ∉ N) * up (Wk S.P 0 0 (PhiDel S.Φ Q) Q lam.wlo lam.whi lam.timed) M
theorem GN_mm {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) (Q : Box) (lam : Record) {N : Set ℝ} (hN : MeasurableSet N) : MM (GN S Q lam N) :=
  MM.indmul (up_meas _ fun n ev => delw_meas hP hΦ Q _ _ _ n ev) (p := fun t _ => t ∉ N) fun e => hN.compl
theorem no_J {S : State} (Q : Box) (lam : Record) {N : Set ℝ} (hN : MeasurableSet N) : J Q.t0 Q.t1 (GN S Q lam N) = kernelNo S.P (PhiDel S.Φ Q) Q lam N := by
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  have m1 : MeasurableSet (Sx Q.t0 Q.t1 n) := Sx_meas _ _ _
  have m2 : MeasurableSet {ts : Fin n → ℝ | ∀ i, ts i ∉ N} := all_meas (E := FreeEvent) (p := fun t _ => t ∉ N) (fun e => hN.compl) ev
  show _ = ∫⁻ ts in Sx Q.t0 Q.t1 n ∩ {ts | ∀ i, ts i ∉ N}, _
  rw [← lintegral_indicator m1, ← lintegral_indicator (m1.inter m2)]
  refine lintegral_congr fun ts => ?_
  have hi : (∀ z ∈ ms ts ev, z.1 ∉ N) ↔ ∀ i, ts i ∉ N := ms_forall (p := fun t _ => t ∉ N)
  by_cases h1 : ts ∈ Sx Q.t0 Q.t1 n
  · rw [Set.indicator_of_mem h1]
    unfold GN
    by_cases h2 : ∀ i, ts i ∉ N
    · rw [Set.indicator_of_mem (show ts ∈ Sx Q.t0 Q.t1 n ∩ {ts | ∀ i, ts i ∉ N} from ⟨h1, h2⟩), ind_t (hi.2 h2), one_mul, up_eq _ _ h1.1]; rfl
    · rw [Set.indicator_of_notMem fun h => h2 h.2, ind_f fun h => h2 (hi.1 h), zero_mul]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h => h1 h.1]
theorem forb_meas (r : CellRec) : MeasurableSet r.forbidden := by
  have : r.forbidden = ⋃ i, Set.Ico (r.ev i).lo ((r.ev i).lo + (r.ev i).len) := by ext; simp [CellRec.forbidden]
  rw [this]; exact .iUnion fun i => measurableSet_Ico
/-- integrand on the torus -/
def GT (S : State) (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (lam : Record) (N : Set ℝ) (M : Multiset Ev) : ℝ≥0∞ := HX.Sh.ind (∀ z ∈ M, Mv m z.2) * GN S (cutBox m hm y) lam N (M.map (lfY m y))
theorem GT_mm {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) {m : ℕ} (hm : 0 < m) (y : Site × ℝ) (lam : Record) {N : Set ℝ} (hN : MeasurableSet N) : MM (GT S m hm y lam N) := by
  refine MM.indmul (G := fun M => GN S (cutBox m hm y) lam N (M.map (lfY m y))) (fun n ev => ?_) (p := fun _ e => Mv m e) fun e => MeasurableSet.const _
  have : (fun ts : Fin n → ℝ => GN S (cutBox m hm y) lam N ((ms ts ev).map (lfY m y))) = fun ts => GN S (cutBox m hm y) lam N (ms (fun i => rr m y.2 (ts i)) fun i => lfE m y.1 (ev i)) := by
    funext ts; unfold ms; rw [Multiset.map_map]; rfl
  rw [this]
  exact (GN_mm hP hΦ (cutBox m hm y) lam hN n _).comp (measurable_pi_lambda _ fun i => (rr_meas m y.2).comp (measurable_pi_apply i))
/-- **the integral on the torus is at most the open kernel** -/
theorem no_rot {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) {m : ℕ} (hm : 0 < m) {y : Site × ℝ} (h0 : 0 ≤ y.2) (h1 : y.2 < m) (lam : Record) {N : Set ℝ} (hN : MeasurableSet N) :
    J 0 (m : ℝ) (GT S m hm y lam N) ≤ kernelNo S.P (PhiDel S.Φ (cutBox m hm y)) (cutBox m hm y) lam N := by
  rw [← no_J _ _ hN]
  exact J_rot hm h0 h1 (GN_mm hP hΦ _ _ hN)
end FH.DT
#print axioms FH.DT.no_rot
