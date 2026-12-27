/-
V84Z_Exact. The jet `zex` of the exact trace with probes: density samples at
fixed times and event slopes integrated over the circle. Its coefficients
ARE ordered traces, by definition of `lord`; proved here are integrability,
the value at zero probes, and the contraction with rows and offsets.

What is NOT claimed: that this jet is the Taylor jet of a perturbed matrix
exponential, or that it agrees with the path expansion (that is H.7).
-/
import FH.V84Z_Lex
import FH.C86Z_Events

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84Z
open FH.V84T FH.W13 FH.W13.Slot FH.C86Z
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ## bounded measurable matrix functions -/
section mb
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

def MB (ν : Measure Ω) (G : Ω → Matrix n n ℂ) : Prop :=
  ∀ i j, Measurable (fun ω => G ω i j) ∧ ∃ C : ℝ, ∀ᵐ ω ∂ν, ‖G ω i j‖ ≤ C

theorem MB.const (A : Matrix n n ℂ) : MB ν fun _ => A :=
  fun i j => ⟨measurable_const, ‖A i j‖, ae_of_all _ fun _ => le_rfl⟩

theorem MB.mul {F G : Ω → Matrix n n ℂ} (hF : MB ν F) (hG : MB ν G) : MB ν fun ω => F ω * G ω := by
  intro i j
  choose cF hcF using fun i j => (hF i j).2
  choose cG hcG using fun i j => (hG i j).2
  refine ⟨?_, ∑ k, cF i k * cG k j, ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hF i k).1.mul (hG k j).1
  · filter_upwards [ae_all_iff.2 fun k => hcF i k, ae_all_iff.2 fun k => hcG k j] with ω h1 h2
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (h1 k) (h2 k) (norm_nonneg _) ((norm_nonneg _).trans (h1 k))

theorem MB.list : ∀ (k : ℕ) (G : Fin k → Ω → Matrix n n ℂ), (∀ i, MB ν (G i)) →
    MB ν fun ω => (List.ofFn fun i => G i ω).prod
  | 0, _, _ => by simpa using MB.const (1 : Matrix n n ℂ)
  | k+1, G, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (MB.list k _ fun i => h i.succ)

theorem MB.gexp {Y : Matrix n n ℂ} (hY : Herm Y) {β : ℝ} {t : Ω → ℝ} (ht : Measurable t)
    (hb : ∀ᵐ ω ∂ν, |t ω| ≤ β) : MB ν fun ω => gexp (t ω) Y := by
  intro i j
  have hc : Continuous fun s : ℝ => HI.gexp s Y i j := (gexp_continuous hY).matrix_elem i j
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable.comp ht, C, ?_⟩
  filter_upwards [hb] with ω h
  exact hC _ (abs_le.mp h)

theorem MB.trace {G : Ω → Matrix n n ℂ} (h : MB ν G) :
    Measurable (fun ω => (G ω).trace) ∧ ∃ C : ℝ, ∀ᵐ ω ∂ν, ‖(G ω).trace‖ ≤ C := by
  choose c hc using fun i => (h i i).2
  refine ⟨Finset.measurable_sum _ fun i _ => (h i i).1, ∑ i, c i, ?_⟩
  filter_upwards [ae_all_iff.2 hc] with ω hω
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hω i)

theorem lord_integrable [IsFiniteMeasure ν] {Y : Matrix n n ℂ} (hY : Herm Y) {β : ℝ} {m : ℕ}
    {A : Fin m → Ω → Matrix n n ℂ} {t : Fin m → Ω → ℝ} (hA : ∀ i, MB ν (A i))
    (ht : ∀ i, Measurable (t i)) (hb : ∀ i, ∀ᵐ ω ∂ν, |t i ω| ≤ β) :
    Integrable (fun ω => lord β Y (fun i => A i ω) fun i => t i ω) ν := by
  classical
  have hw (σ : Equiv.Perm (Fin m)) := ((MB.const (ν := ν) (gexp β Y)).mul (MB.list m _ fun i =>
    ((MB.gexp hY (ht (σ i)).neg (by simpa only [Pi.neg_apply, abs_neg] using hb (σ i))).mul (hA (σ i))).mul
      (MB.gexp hY (ht (σ i)) (hb (σ i))))).trace
  have e : (fun ω => lord β Y (fun i => A i ω) fun i => t i ω) = fun ω => ∑ σ : Equiv.Perm (Fin m),
      if StrictMono (key (fun i => t i ω) ∘ σ) then (gexp β Y * (List.ofFn fun i =>
        gexp (-(t (σ i) ω)) Y * A (σ i) ω * gexp (t (σ i) ω) Y).prod).trace else 0 := by
    funext ω
    rw [Finset.sum_eq_single (srt fun i => t i ω), if_pos (srt_mono _)]
    · unfold lord word tr prodz
      rw [List.map_ofFn]
      rfl
    · exact fun τ _ hn => if_neg fun hh => hn (mono_unique hh (srt_mono _))
    · exact fun hh => (hh (Finset.mem_univ _)).elim
  rw [e]
  refine integrable_finset_sum _ fun σ _ => ?_
  obtain ⟨hm, C, hC⟩ := hw σ
  have hs : MeasurableSet {ω | StrictMono (key (fun i => t i ω) ∘ σ)} := by
    have : {ω | StrictMono (key (fun i => t i ω) ∘ σ)} = ⋂ i, ⋂ j, ⋂ (_ : i < j),
        ({ω | t (σ j) ω < t (σ i) ω} ∪ {ω | t (σ i) ω = t (σ j) ω ∧ σ i < σ j}) := by
      ext ω
      simp [StrictMono, key_lt]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_lt (ht _) (ht _)).union
      ((measurableSet_eq_fun (ht _) (ht _)).inter (MeasurableSet.const _))
  refine Integrable.of_bound (C := |C|) (Measurable.ite hs hm measurable_const).aestronglyMeasurable ?_
  filter_upwards [hC] with ω h
  split
  · exact h.trans (le_abs_self _)
  · simp
end mb

/-! ## the jet -/
variable {T X E : Type} [Fintype T] [Fintype X] [Fintype E]

/-- probe data on the circle of length β -/
structure Src (n T X E : Type) [Fintype n] [DecidableEq n] where
  β : ℝ
  Y : Matrix n n ℂ
  N : X → Matrix n n ℂ
  s : T → ℝ
  O : ℝ → E → Matrix n n ℂ

structure Src.Ok (Z : Src n T X E) : Prop where
  pos : 0 < Z.β
  herm : Herm Z.Y
  samp : ∀ t, 0 ≤ Z.s t ∧ Z.s t ≤ Z.β
  slope : ∀ e i j, Measurable (fun r => Z.O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖Z.O r e i j‖ ≤ C

variable (Z : Src n T X E)

def Src.op : Option (Coord T X E) → ℝ → Matrix n n ℂ
  | none, _ => 1
  | some (.inl (_,x)), _ => Z.N x
  | some (.inr e), r => Z.O r e

def Src.tm : Option (Coord T X E) → ℝ → ℝ
  | none, _ => 0
  | some (.inl (t,_)), _ => Z.s t
  | some (.inr _), r => r

/-- an event slot is integrated, the variable of any other slot is dummy -/
def Src.ms : Option (Coord T X E) → Measure ℝ
  | some (.inr _) => volume.restrict (Set.Ioc 0 Z.β)
  | _ => Measure.dirac 0

abbrev R4 := ℝ × ℝ × ℝ × ℝ
def nu (μ : Fin 4 → Measure ℝ) : Measure R4 := (μ 0).prod ((μ 1).prod ((μ 2).prod (μ 3)))

/-- **The exact jet.** Not normalized. -/
def zex : Jet (Coord T X E) := fun u =>
  ∫ r : R4, lord Z.β Z.Y (fun i => Z.op (u i) (quad ℝ r i)) (fun i => Z.tm (u i) (quad ℝ r i))
    ∂nu fun i => Z.ms (u i)

instance (a : Option (Coord T X E)) : IsFiniteMeasure (Z.ms a) := by
  rcases a with _ | (⟨t,x⟩ | e) <;> unfold Src.ms <;> infer_instance

instance nu_fin (μ : Fin 4 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] : IsFiniteMeasure (nu μ) := by
  unfold nu; infer_instance

theorem quad_meas (i : Fin 4) : Measurable fun r : R4 => quad ℝ r i := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  · exact measurable_snd.comp (measurable_snd.comp measurable_snd)

theorem nu_ae {μ : Fin 4 → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] (i : Fin 4) {q : ℝ → Prop}
    (h : ∀ᵐ x ∂μ i, q x) : ∀ᵐ r ∂nu μ, q (quad ℝ r i) := by
  unfold nu
  fin_cases i
  · exact Measure.quasiMeasurePreserving_fst.ae h
  · exact (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae h
  · exact (Measure.quasiMeasurePreserving_fst.comp
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae h
  · exact (Measure.quasiMeasurePreserving_snd.comp
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae h

variable {Z}

theorem zex_int (hZ : Z.Ok) (u : Slot (Coord T X E)) :
    Integrable (fun r : R4 => lord Z.β Z.Y (fun i => Z.op (u i) (quad ℝ r i))
      (fun i => Z.tm (u i) (quad ℝ r i))) (nu fun i => Z.ms (u i)) := by
  refine lord_integrable hZ.herm (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rcases u i with _ | (⟨t,x⟩ | e)
    · exact MB.const _
    · exact MB.const _
    · intro a b
      obtain ⟨hm, C, hC⟩ := hZ.slope e a b
      exact ⟨hm.comp (quad_meas i), C, ae_of_all _ fun r => hC _⟩
  · rcases u i with _ | (⟨t,x⟩ | e)
    · exact measurable_const
    · exact measurable_const
    · exact quad_meas i
  · refine nu_ae i (q := fun x => |Z.tm (u i) x| ≤ Z.β) ?_
    rcases u i with _ | (⟨t,x⟩ | e)
    · exact ae_of_all _ fun _ => by simpa [Src.tm] using hZ.pos.le
    · refine ae_of_all _ fun _ => ?_
      change |Z.s t| ≤ Z.β
      rw [abs_of_nonneg (hZ.samp t).1]; exact (hZ.samp t).2
    · change ∀ᵐ x ∂volume.restrict (Set.Ioc 0 Z.β), |x| ≤ Z.β
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [abs_of_pos hx.1]; exact hx.2

/-- **The vacant coefficient is the partition function.** -/
theorem zex_zero (hZ : Z.Ok) : Jet.zeroProbe (zex Z) = (gexp Z.β Z.Y).trace := by
  change ∫ r : R4, lord Z.β Z.Y (fun _ => 1) (fun _ => 0) ∂nu (fun _ => Measure.dirac 0) = _
  have : IsProbabilityMeasure (nu fun _ => Measure.dirac (0:ℝ)) := by unfold nu; infer_instance
  rw [integral_const, show (nu fun _ => Measure.dirac (0:ℝ)).real Set.univ = 1 by simp [Measure.real], one_smul]
  unfold lord word tr prodz
  rw [List.map_ofFn]
  have : (fun x : Matrix n n ℂ × ℝ => hz Z.Y x.1 x.2) ∘ (fun i : Fin 4 =>
      ((fun _ => (1 : Matrix n n ℂ)) ((srt fun _ => (0:ℝ)) i), (fun _ => (0:ℝ)) ((srt fun _ => (0:ℝ)) i))) =
      fun _ => 1 := by
    funext i; exact hz_one hZ.herm 0
  rw [this]
  simp

/-! ## contraction -/

/-- what a slot is used for -/
inductive Kd (T : Type) | ev | at (t : T) | no

variable (Z) in
def Kd.op (p : Coord T X E → ℂ) (o : ℂ) : Kd T → ℝ → Matrix n n ℂ
  | .ev, r => ∑ e, p (.inr e) • Z.O r e
  | .at t, _ => ∑ x, p (.inl (t,x)) • Z.N x + o • 1
  | .no, _ => o • 1
variable (Z) in
def Kd.tm : Kd T → ℝ → ℝ
  | .ev, r => r
  | .at t, _ => Z.s t
  | .no, _ => 0
variable (Z) in
def Kd.ms : Kd T → Measure ℝ
  | .ev => volume.restrict (Set.Ioc 0 Z.β)
  | _ => Measure.dirac 0

/-- The test function p and the offset o are supported on the kind. -/
def Kd.Fit (p : Coord T X E → ℂ) (o : ℂ) : Kd T → Prop
  | .ev => o = 0 ∧ ∀ a, p (.inl a) = 0
  | .at t => (∀ e, p (.inr e) = 0) ∧ ∀ t' x, t' ≠ t → p (.inl (t',x)) = 0
  | .no => ∀ a, p a = 0

theorem Kd.op_sum (k : Kd T) {p : Coord T X E → ℂ} {o : ℂ} (h : k.Fit p o) (r : ℝ) :
    k.op Z p o r = ∑ a, coef p o a • Z.op a r := by
  classical
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases k with
  | ev => simp [Kd.op, coef, Src.op, h.1, h.2]
  | «at» t =>
    rw [Finset.sum_eq_single t (fun t' _ ht => Finset.sum_eq_zero fun x _ => by
      simp [coef, h.2 t' x ht]) (by simp)]
    simp [Kd.op, coef, Src.op, h.1, add_comm]
  | no => simp [Kd.op, coef, Src.op, show ∀ a, p a = 0 from h]

theorem Kd.agree (k : Kd T) {p : Coord T X E → ℂ} {o : ℂ} (h : k.Fit p o)
    {a : Option (Coord T X E)} (ha : coef p o a ≠ 0) :
    k.ms Z = Z.ms a ∧ ∀ r, Z.op a r = 1 ∨ k.tm Z r = Z.tm a r := by
  classical
  cases k with
  | ev =>
    rcases a with _ | (b | e)
    · exact (ha h.1).elim
    · exact (ha (h.2 b)).elim
    · exact ⟨rfl, fun _ => Or.inr rfl⟩
  | «at» t =>
    rcases a with _ | (⟨t',x⟩ | e)
    · exact ⟨rfl, fun _ => Or.inl rfl⟩
    · by_cases ht : t' = t
      · subst ht; exact ⟨rfl, fun _ => Or.inr rfl⟩
      · exact (ha (h.2 t' x ht)).elim
    · exact (ha (h.1 e)).elim
  | no =>
    rcases a with _ | b
    · exact ⟨rfl, fun _ => Or.inl rfl⟩
    · exact (ha (h b)).elim

/-- the contraction at fixed times -/
theorem con_point (hZ : Z.Ok) (k : Fin 4 → Kd T) (p : Fin 4 → Coord T X E → ℂ) (o : Fin 4 → ℂ)
    (h : ∀ i, (k i).Fit (p i) (o i)) (x : Fin 4 → ℝ) :
    lord Z.β Z.Y (fun i => (k i).op Z (p i) (o i) (x i)) (fun i => (k i).tm Z (x i)) =
      ∑ u : Slot (Coord T X E), (∏ i, coef (p i) (o i) (u i)) *
        lord Z.β Z.Y (fun i => Z.op (u i) (x i)) (fun i => Z.tm (u i) (x i)) := by
  have e : (fun i => (k i).op Z (p i) (o i) (x i)) =
      fun i => ∑ a, coef (p i) (o i) a • Z.op a (x i) := funext fun i => (k i).op_sum (h i) (x i)
  rw [e]
  refine (lord_expand (Y := Z.Y) Z.β (fun i a => coef (p i) (o i) a) (fun i a => Z.op a (x i))
    (fun i => (k i).tm Z (x i))).trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ∏ i, coef (p i) (o i) (u i) = 0
  · rw [hu, zero_mul, zero_mul]
  · refine congrArg (fun z => (∏ i, coef (p i) (o i) (u i)) * z) ?_
    exact lord_moves hZ.herm _ _ fun i =>
      ((k i).agree (h i) (Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ i))).2 _

/-- **Contraction of the exact jet.** Rows, offsets of any size and event
slopes enter as one ordered trace of the full insertions. -/
theorem con_zex (hZ : Z.Ok) (k : Fin 4 → Kd T) (p : Fin 4 → Coord T X E → ℂ) (o : Fin 4 → ℂ)
    (h : ∀ i, (k i).Fit (p i) (o i)) :
    con p o (zex Z) = ∫ r : R4, lord Z.β Z.Y (fun i => (k i).op Z (p i) (o i) (quad ℝ r i))
      (fun i => (k i).tm Z (quad ℝ r i)) ∂nu fun i => (k i).ms Z := by
  have ex (r : R4) : lord Z.β Z.Y (fun i => (k i).op Z (p i) (o i) (quad ℝ r i))
      (fun i => (k i).tm Z (quad ℝ r i)) = ∑ u : Slot (Coord T X E), (∏ i, coef (p i) (o i) (u i)) *
        lord Z.β Z.Y (fun i => Z.op (u i) (quad ℝ r i)) (fun i => Z.tm (u i) (quad ℝ r i)) :=
    con_point hZ k p o h (quad ℝ r)
  have me (u : Slot (Coord T X E)) (hu : ∏ i, coef (p i) (o i) (u i) ≠ 0) :
      (fun i => (k i).ms Z) = fun i => Z.ms (u i) := funext fun i =>
    ((k i).agree (h i) (Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ i))).1
  simp only [ex]
  rw [con_eq, integral_finset_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : ∏ i, coef (p i) (o i) (u i) = 0
    · simp [hu]
    · rw [integral_const_mul, me u hu]; rfl
  · intro u _
    by_cases hu : ∏ i, coef (p i) (o i) (u i) = 0
    · simp [hu]
    · rw [me u hu]; exact (zex_int hZ u).const_mul _

end FH.V84Z
#print axioms FH.V84Z.zex_int
#print axioms FH.V84Z.zex_zero
#print axioms FH.V84Z.con_zex
