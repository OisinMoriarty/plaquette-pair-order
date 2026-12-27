/-
FH.P_MeasG: **`measG_all : MeasG M` for every model `M`** (field `core.meas`): the weight of a history and the event `𝓔` of Lemma G.15 are measurable in the times.
Also summability of the potential over supports that meet a finite set of cells (`sum_bd`). No axioms, no `sorry`.
-/
import FH.P_Meas
import FH.U_G15

open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH
lemma meas_tsum {ι X : Type} [Countable ι] [MeasurableSpace X] {f : ι → X → ℝ} (h : ∀ i, Measurable (f i)) (hs : ∀ x, Summable fun i => f i x) : Measurable fun x => ∑' i, f i x := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι)) (f := fun s x => ∑ i ∈ s, f i x) (fun s => Finset.measurable_fun_sum s fun i _ => h i) ?_
  exact tendsto_pi_nhds.mpr fun x => (hs x).hasSum
section bd
variable {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ)
include hΦ
/-- a family of terms of the potential, all of whose nonempty supports meet the finite set `T`: finite partial sums are at most `β_∅ + |T| ε₀` -/
lemma sum_bd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (T : Finset Cell) (h : History) (m : FHG.Marks) (c : Finset Cell → ℝ), (∀ X, |c X| ≤ 1) → (∀ X, X.Nonempty → c X ≠ 0 → ∃ z ∈ T, z ∈ X) →
    ∀ S : Finset (Finset Cell), ∑ X ∈ S, |c X * Φ X h m| ≤ (if c ∅ = 0 then 0 else B0) + T.card * ε₀ := by
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X ⟨fun _ => .e, []⟩ [])
  refine ⟨β ∅, b0 _, fun T h m c c1 c2 S => ?_⟩
  classical
  have t1 : ∀ X ∈ S, |c X * Φ X h m| ≤ (if X = ∅ then (if c ∅ = 0 then 0 else β ∅) else 0) + ∑ z ∈ T, if z ∈ X then β X else 0 := fun X _ => by
    have p : 0 ≤ ∑ z ∈ T, if z ∈ X then β X else 0 := Finset.sum_nonneg fun z _ => by split_ifs; exacts [b0 X, le_rfl]
    have q : |c X * Φ X h m| ≤ β X := by rw [abs_mul]; exact (mul_le_mul (c1 X) (b1 X h m) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    by_cases h0 : c X = 0
    · rw [h0, zero_mul, abs_zero]; refine add_nonneg ?_ p; split_ifs <;> first | exact le_rfl | exact b0 _
    · rcases X.eq_empty_or_nonempty with rfl | hX
      · rw [if_pos rfl, if_neg h0]; linarith
      · obtain ⟨z, hz, hzX⟩ := c2 X hX h0
        rw [if_neg hX.ne_empty, zero_add]
        refine q.trans ?_
        have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by beta_reduce; split_ifs; exacts [b0 X, le_rfl]) hz
        beta_reduce at this; rwa [if_pos hzX] at this
  refine (Finset.sum_le_sum t1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite_eq']; split_ifs <;> first | exact le_rfl | exact b0 _
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) (b2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.mp hX).2)
    exact le_mul_of_one_le_left (b0 X) (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (cdiam X); linarith))
lemma sum_ok (T : Finset Cell) (h : History) (m : FHG.Marks) (c : Finset Cell → ℝ) (c1 : ∀ X, |c X| ≤ 1) (c2 : ∀ X, X.Nonempty → c X ≠ 0 → ∃ z ∈ T, z ∈ X) : Summable fun X => c X * Φ X h m := by
  obtain ⟨B0, -, H⟩ := sum_bd hΦ
  exact (summable_of_sum_le (fun X => abs_nonneg _) (H T h m c c1 c2)).of_abs
/-- cells near a box -/
def Tb (Q : Box) : Finset Cell := Q.sites ×ˢ Finset.Icc (⌊Q.t0⌋ - 1) ⌈Q.t1⌉
omit hΦ in
lemma Tb_mem {Q : Box} {z : Cell} (h1 : z.1 ∈ Q.sites) (h2 : Q.t0 < z.2 + 1) (h3 : (z.2 : ℝ) ≤ Q.t1) : z ∈ Tb Q := by
  refine Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have : (⌊Q.t0⌋ : ℝ) < ((z.2 + 1 : ℤ) : ℝ) := (Int.floor_le _).trans_lt (by push_cast; exact h2)
    have := Int.cast_lt.mp this; omega
  · have : (z.2 : ℝ) ≤ (⌈Q.t1⌉ : ℝ) := h3.trans (Int.le_ceil _)
    exact_mod_cast this
/-- **the potential of a box is measurable in the times** -/
lemma phiOn_meas {X : Type} [MeasurableSpace X] {L : X → List Timed} (hL : TameA L) (Q : Box) (ext : FHG.ExtM) (w : Word) (m : FHG.Marks) : Measurable fun x => FHG.PhiOnM Φ Q ext m ⟨w, L x⟩ := by
  classical
  cases ext with
  | open_ =>
    have e : (fun x => FHG.PhiOnM Φ Q .open_ m ⟨w, L x⟩) = fun x => ∑' Y, (if Q.inside Y then (1:ℝ) else 0) * Φ Y ⟨w, L x⟩ m := by
      funext x; unfold FHG.PhiOnM; exact tsum_congr fun Y => by split_ifs <;> simp
    rw [e]
    refine meas_tsum (fun Y => (hL.phi hΦ Y w m).const_mul _) fun x => sum_ok hΦ (Tb Q) _ _ _ (fun Y => by split_ifs <;> simp) fun Y hY h0 => ?_
    have h : Q.inside Y := by by_contra hc; exact h0 (if_neg hc)
    obtain ⟨z, hz⟩ := hY
    obtain ⟨a, b⟩ := h z hz
    have b' := b (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl, by linarith⟩)
    exact ⟨z, Tb_mem a (by linarith [b'.1]) b'.2, hz⟩
  | cond h₀ m₀ =>
    have e : (fun x => FHG.PhiOnM Φ Q (.cond h₀ m₀) m ⟨w, L x⟩) = fun x => ∑' Y, (if Q.meets Y then (1:ℝ) else 0) * Φ Y ⟨h₀.w, chron (h₀.acts ++ L x)⟩ (m₀ ++ m) := by
      funext x; unfold FHG.PhiOnM; exact tsum_congr fun Y => by unfold merge; split_ifs <;> simp
    rw [e]
    refine meas_tsum (fun Y => (((TameA.const h₀.acts).append hL).chron.phi hΦ Y h₀.w (m₀ ++ m)).const_mul _) fun x => sum_ok hΦ (Tb Q) _ _ _ (fun Y => by split_ifs <;> simp) fun Y hY h0 => ?_
    have h : Q.meets Y := by by_contra hc; exact h0 (if_neg hc)
    obtain ⟨z, hz, a, t, t1, t2⟩ := h
    exact ⟨z, Tb_mem a (t2.1.trans t1.2) (t1.1.trans t2.2.le), hz⟩
/-- **the weight of a history is measurable in the times** -/
theorem weight_meas (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Q : Box) (ext : FHG.ExtM) (w w' : Word) (pres : List Timed) {n : ℕ} (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => weight P g b (FHG.PhiOnM Φ Q ext []) Q w w' pres ts ev := by
  classical
  have hL : TameA fun ts : Fin n → ℝ => allActs pres ts ev := ((TameA.const pres).append (TameA.ofFn fun i => ((ev i).units, (ev i).isPin))).chron
  have hO : Measurable fun ts : Fin n → ℝ => occupation Q w (allActs pres ts ev) := hL.occ w (fun v => (count Q.sites v : ℝ)) Q.t0 Q.t1
  unfold weight
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (Measurable.const_mul (Real.measurable_exp.comp ?_) _)) measurable_const
  · refine (MeasurableSet.const _).inter ?_
    exact measurableSet_setOf.mpr (hL.run w fun o => ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = w' x)
  · refine ((hO.const_mul _).add (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _)).add (phiOn_meas hΦ hL Q ext w [])
    unfold current; fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact hO.sub_const _
end bd

/-! ## the event `𝓔` -/
lemma list_sum_meas {X ι : Type} [MeasurableSpace X] (l : List ι) {g : ι → X → ℝ} (h : ∀ i ∈ l, Measurable (g i)) : Measurable fun x => (l.map fun i => g i x).sum := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
lemma logp_meas : Measurable logp := measurable_const.max Real.measurable_log
lemma dh_meas : Measurable FHG.dh := by
  have : FHG.dh = fun v : ℝ => |v - (⌊2 * v + 1 / 2⌋ : ℝ) / 2| := by funext v; unfold FHG.dh; rw [round_eq]
  rw [this]
  have fl : Measurable fun x : ℝ => (⌊x⌋ : ℝ) := Monotone.measurable fun a b h => Int.cast_le.mpr (Int.floor_mono h)
  exact continuous_abs.measurable.comp (measurable_id.sub ((fl.comp ((measurable_const.mul measurable_id).add_const _)).div_const _))
lemma halves_tame (Q' : Box) {n : ℕ} (ev : Fin n → FreeEvent) : Tame fun ts : Fin n → ℝ => ((FHG.halves Q' ⟨n, ts, ev⟩).map (·.t)).map fun t => (t, ()) := by
  classical
  have e : (fun ts : Fin n → ℝ => ((FHG.halves Q' ⟨n, ts, ev⟩).map (·.t)).map fun t => (t, ())) = fun ts => (List.finRange n).flatMap fun i =>
      if Q'.t0 < ts i ∧ ts i < Q'.t1 then (match ev i with
        | .move x h a b a' b' => if x ∈ Q'.sites ∧ nbr x h ∉ Q'.sites then [(ts i, ())] else if x ∉ Q'.sites ∧ nbr x h ∈ Q'.sites then [(ts i, ())] else []
        | .pin .. => []) else [] := by
    funext ts; unfold FHG.halves; rw [List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    dsimp only
    cases ev i with
    | move x h a b a' b' => dsimp only; split_ifs <;> rfl
    | pin x a a' => split_ifs <;> rfl
  rw [e]
  have one : ∀ i : Fin n, Tame fun ts : Fin n → ℝ => [(ts i, ())] := fun i => Tame.of [((fun ts : Fin n → ℝ => ts i), ())] fun j hj => by rw [List.mem_singleton.mp hj]; exact measurable_pi_apply i
  refine Tame.flat _ fun i _ => Tame.ite ?_ ?_ Tame.nil
  · exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
  · cases ev i with
    | move x h a b a' b' => dsimp only; split_ifs; exacts [one i, one i, Tame.nil]
    | pin x a a' => exact Tame.nil
lemma gaps_meas {X : Type} [MeasurableSpace X] {v : X → List ℝ} (h : Tame fun x => (v x).map fun t => (t, ())) {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun x => ((gaps (v x)).map f).sum := by
  have e : ∀ x, (v x).mergeSort (fun a b => decide (a ≤ b)) = (((v x).map fun t => (t, ())).mergeSort fun a b => decide (a.1 ≤ b.1)).map Prod.fst := fun x => by
    rw [← List.map_mergeSort (f := fun t : ℝ => (t, ())) (r := fun a b => decide (a ≤ b)) (s := fun a b : ℝ × Unit => decide (a.1 ≤ b.1)) fun i _ j _ => rfl, List.map_map]
    exact (List.map_id _).symm
  unfold gaps; simp only [e]
  refine h.sort.fn (F := fun _ l => ((((l.map Prod.fst).zip (l.map Prod.fst).tail).map fun q => q.2 - q.1).map f).sum) fun I hI => ?_
  have z : ∀ x, (((((evL I x).map Prod.fst).zip ((evL I x).map Prod.fst).tail).map fun q => q.2 - q.1).map f) = (I.zip I.tail).map fun q => f (q.2.1 x - q.1.1 x) := fun x => by
    simp only [evL, List.map_map, ← List.map_tail, List.zip_map]; rfl
  simp only [z]
  refine list_sum_meas _ fun q hq => hf.comp ?_
  obtain ⟨a, b⟩ := List.of_mem_zip hq
  exact (hI _ (List.mem_of_mem_tail b)).sub (hI _ a)
theorem evE_meas (Q' : Box) (D Cq Ce : ℝ) {n : ℕ} (ev : Fin n → FreeEvent) : MeasurableSet {ts : Fin n → ℝ | FHG.EvE Q' D Cq Ce ⟨n, ts, ev⟩} := by
  have h := halves_tame Q' ev
  have len : Measurable fun ts : Fin n → ℝ => (((FHG.halves Q' ⟨n, ts, ev⟩).map (·.t)).length : ℝ) := by
    have := h.fn (F := fun _ l => (l.length : ℝ)) fun I _ => by unfold evL; simp only [List.length_map]; exact measurable_const
    simpa only [List.length_map] using this
  have sm : ∀ {f : ℝ → ℝ}, Measurable f → Measurable fun ts : Fin n → ℝ => (((FHG.halves Q' ⟨n, ts, ev⟩).map (·.t)).map f).sum := fun {f} hf => by
    have := h.fn (F := fun _ l => ((l.map Prod.fst).map f).sum) fun I hI => by
      unfold evL; simp only [List.map_map]; exact list_sum_meas I (g := fun i x => f (i.1 x)) fun i hi => hf.comp (hI i hi)
    simpa only [List.map_map] using this
  unfold FHG.EvE
  refine (measurableSet_le len measurable_const).inter (measurableSet_le ((gaps_meas h ?_).add (sm ?_)) measurable_const)
  · exact logp_meas.comp (measurable_const.div measurable_id)
  · exact logp_meas.comp (measurable_const.div dh_meas)
/-- **the field `core.meas`, for every model** -/
theorem measG_all (M : FHG.Model) : FHGR.MeasG M := fun F q μ m D z0 b ext Q lam hΦ n ev => ⟨weight_meas hΦ _ _ _ _ _ _ _ _ _, fun Q' D' Cq Ce => evE_meas Q' D' Cq Ce ev⟩
/-- the same for the form used in FH.X_G -/
theorem measG_X (M : FHG.Model) : FHGR.U.MeasG M := fun F q μ m D z0 b ext Q lam hΦ n ev => ⟨weight_meas hΦ.toPotOkM _ _ _ _ _ _ _ _ _, fun Q' D' Cq Ce => evE_meas Q' D' Cq Ce ev⟩
end FH.P
#print axioms FH.P.measG_X
#print axioms FH.P.measG_all
