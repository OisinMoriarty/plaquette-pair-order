/-
FH.HX_WZC: **`Cut27 M` for every model `M`** (Lemma B.7(2) around the inner cube, l. 2981 ff.): words at the time faces and crossing moves of `Q'` are kept, the rest is cut along the 26 boxes. Of the prefix only (A1) is used.
No axioms, no `sorry`.
-/
import FH.HX_WZN
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
section meas
variable {X : Type} [MeasurableSpace X]
open Classical in
theorem tameA_ite {L : X → List Timed} {T : X → Prop} (hT : MeasurableSet {x | T x}) (h : P.TameA L) : P.TameA fun x => if T x then L x else [] := by
  obtain ⟨a, ha, ea⟩ := h
  refine ⟨fun x => if T x then a x else [], P.Tame.ite hT ha P.Tame.nil, fun x => ?_⟩
  by_cases hx : T x <;> simp [hx, ea]
theorem tameA_one {t : X → ℝ} (ht : Measurable t) (us : List Unit1) (p : Bool) : P.TameA fun x => [(⟨t x, us, p⟩ : Timed)] :=
  ⟨P.evL [(t, (us, p))], P.Tame.of _ fun i hi => by rw [List.mem_singleton.1 hi]; exact ht, fun x => rfl⟩
theorem hv_tame (B : Box) {n : ℕ} (ev : Fin n → FreeEvent) : P.TameA fun s : Fin n → ℝ => (hv B (lst s ev)).map toT := by
  classical
  have e : (fun s : Fin n → ℝ => (hv B (lst s ev)).map toT) = fun s => (List.finRange n).flatMap fun i => (hv1 B (s i, ev i)).map toT := by
    funext s; unfold hv lst; rw [List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
  rw [e]
  refine P.TameA.flat _ fun i _ => ?_
  have m : MeasurableSet {s : Fin n → ℝ | B.t0 < s i ∧ s i < B.t1} := (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
  cases h : ev i with
  | pin => exact P.TameA.const []
  | move x o a b a' b' =>
    by_cases h1 : x ∈ B.sites ∧ FH.nbr x o ∉ B.sites
    · have := tameA_ite m (tameA_one (measurable_pi_apply i) [⟨x, a, a'⟩] false)
      convert this using 2 with s
      unfold hv1; dsimp only; split_ifs <;> first | rfl | (exfalso; tauto)
    · by_cases h2 : x ∉ B.sites ∧ FH.nbr x o ∈ B.sites
      · have := tameA_ite m (tameA_one (measurable_pi_apply i) [⟨FH.nbr x o, b, b'⟩] false)
        convert this using 2 with s
        unfold hv1; dsimp only; split_ifs <;> first | rfl | (exfalso; tauto)
      · convert P.TameA.const (X := Fin n → ℝ) [] using 2 with s
        unfold hv1; dsimp only; split_ifs <;> first | rfl | (exfalso; tauto)
/-- the open kernel is measurable in the prescribed actions -/
theorem ker_meas {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Q : Box) (w w' : Word) {L : X → List Timed} (hL : FH.P.TameA L) :
    Measurable fun x => FHG.kernelF P g b (FHG.PhiOnM Φ Q .open_ []) Q w w' (L x) fun _ => 1 := by
  classical
  unfold FHG.kernelF
  refine Measurable.ennreal_tsum fun n => Measurable.ennreal_tsum fun ev => ?_
  have hA : FH.P.TameA fun z : X × (Fin n → ℝ) => allActs (L z.1) z.2 ev := ((hL.comp measurable_fst).append ((FH.P.TameA.ofFn fun i => ((ev i).units, (ev i).isPin)).comp measurable_snd)).chron
  have hO : Measurable fun z : X × (Fin n → ℝ) => occupation Q w (allActs (L z.1) z.2 ev) := hA.occ w (fun v => (count Q.sites v : ℝ)) Q.t0 Q.t1
  have key : Measurable fun z : X × (Fin n → ℝ) => weight P g b (FHG.PhiOnM Φ Q .open_ []) Q w w' (L z.1) z.2 ev * 1 := by
    refine Measurable.mul_const ?_ _
    unfold weight
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (Measurable.const_mul (Real.measurable_exp.comp ?_) _)) measurable_const
    · refine (MeasurableSet.const _).inter ?_
      exact measurableSet_setOf.mpr (hA.run w fun o => ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = w' x)
    · refine ((hO.const_mul _).add (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _)).add (FH.P.phiOn_meas hΦ hA Q .open_ w [])
      unfold current; fin_cases i
      · exact measurable_const
      · exact measurable_const
      · exact hO.sub_const _
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (simplex Q n)) key
end meas
/-! ## the axes of the frame -/
open FHGR in
theorem axZ_fr {x x' : ℤ} {L L' : ℕ} (h1 : x ≤ x') (h2 : x' + L' ≤ x + L) : AxZ (Finset.univ : Finset (Fin 3)) (fun i => (axI x L x' L' i).1) (fun i => (axI x L x' L' i).2) x L where
  sub := fun i _ => by fin_cases i <;> simp [axI] <;> omega
  cov := fun z z1 z2 => by
    by_cases a : z < x'
    · exact ⟨0, Finset.mem_univ _, by simp [axI]; omega⟩
    · by_cases b : z < x' + L'
      · exact ⟨1, Finset.mem_univ _, by simp [axI]; omega⟩
      · exact ⟨2, Finset.mem_univ _, by simp [axI]; omega⟩
  dis := fun i _ j _ z => by fin_cases i <;> fin_cases j <;> simp [axI] <;> omega
  sum := by simp only [Fin.sum_univ_three]; simp [axI]; omega
open FHGR in
theorem axR_fr {t s t' s' : ℝ} (h1 : 1 ≤ t' - t) (h2 : 1 ≤ s' - t') (h3 : 1 ≤ s - s') : AxR (Finset.univ : Finset (Fin 3)) (fun i => (axT t s t' s' i).1) (fun i => (axT t s t' s' i).2) t (s - t) {t', s'} where
  sub := fun i _ => by fin_cases i <;> simp [axT] <;> (try constructor) <;> linarith
  cov := fun z z1 z2 hS => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    rcases lt_or_gt_of_ne hS.1 with a | a
    · exact ⟨0, Finset.mem_univ _, by simp [axT]; exact ⟨z1, a⟩⟩
    · rcases lt_or_gt_of_ne hS.2 with b | b
      · exact ⟨1, Finset.mem_univ _, by simp [axT]; exact ⟨a, b⟩⟩
      · exact ⟨2, Finset.mem_univ _, by simp [axT]; exact ⟨b, by linarith⟩⟩
  dis := fun i _ j _ z => by fin_cases i <;> fin_cases j <;> simp [axT] <;> intros <;> linarith
  sum := by simp only [Fin.sum_univ_three]; simp [axT]
  cnt := by simp
  one := fun i _ => by fin_cases i <;> simp [axT] <;> linarith
end FH.HX.Cu
#print axioms FH.HX.Cu.ker_meas
#print axioms FH.HX.Cu.axR_fr
