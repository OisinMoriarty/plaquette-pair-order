/-
FH.SY_Meas: **the prefix is measurable in the times** (clause `meas` of `SymB`; Theorem C.11(b), l. 1249), for fixed words, units and pin flags, at every rate and field: from the clauses "reads" and "measurable" of the functions of the stage (`PotM`; proved without (LC_j) in FH.SY_MsrL).
The value of `prefTB` at a list of times is taken at a torus history that is CHOSEN; it does not depend on the choice, and on each of the countably many order types the choice can be made by the change of times of FH.SY_Time, which is measurable. No axioms, no `sorry`.
-/
import FH.SY_Time
import FH.SY_MsrL
open MeasureTheory
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB valB mrX mkS
open FHG hiding Fld C17
open FH (Unit1 Timed cellTime History)
theorem meas_code {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] {κ : α → γ} (hκ : Measurable κ) {f : α → β}
    (h : ∀ v, ∃ G : α → β, Measurable G ∧ ∀ a, κ a = v → f a = G a) : Measurable f := by
  choose G hG e using h
  intro B hB
  have : f ⁻¹' B = ⋃ v, κ ⁻¹' {v} ∩ G v ⁻¹' B := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨κ a, rfl, by rwa [← e _ a rfl]⟩, fun ⟨v, h1, h2⟩ => by rwa [e v a h1]⟩
  rw [this]; exact MeasurableSet.iUnion fun v => (hκ (measurableSet_singleton v)).inter (hG v hB)
section code
variable {n : ℕ}
lemma fl_meas : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun m => by
  have : (Int.floor : ℝ → ℤ) ⁻¹' {m} = Set.Ico (m:ℝ) (m + 1) := by ext x; simp [Int.floor_eq_iff]
  rw [this]; exact measurableSet_Ico
lemma ce_meas : Measurable (Int.ceil : ℝ → ℤ) := measurable_to_countable' fun m => by
  have : (Int.ceil : ℝ → ℤ) ⁻¹' {m} = Set.Ioc ((m:ℝ) - 1) m := by ext x; simp [Int.ceil_eq_iff]
  rw [this]; exact measurableSet_Ioc
/-- the order type -/
def cod (ts : Fin n → ℝ) : (Fin n × Fin n → Bool) × (Fin n → ℤ) × (Fin n → ℤ) := (fun p => decide (ts p.1 ≤ ts p.2), fun i => ⌊ts i⌋, fun i => ⌈ts i⌉)
lemma cod_meas : Measurable (cod (n := n)) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun p => ?_) (Measurable.prodMk (measurable_pi_lambda _ fun i => fl_meas.comp (measurable_pi_apply i)) (measurable_pi_lambda _ fun i => ce_meas.comp (measurable_pi_apply i)))
  refine measurable_to_bool ?_
  have : (fun ts : Fin n → ℝ => decide (ts p.1 ≤ ts p.2)) ⁻¹' {true} = {ts | ts p.1 ≤ ts p.2} := by ext; simp
  rw [this]; exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
lemma cod_same {t0 t1 : Fin n → ℝ} (h : cod t0 = cod t1) : SameT t0 t1 := by
  simp only [cod, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rintro (a | a) (b | b)
  · exact Iff.rfl
  · show (a:ℝ) ≤ t0 b ↔ (a:ℝ) ≤ t1 b
    rw [← Int.le_floor, ← Int.le_floor, congrFun h2 b]
  · show t0 a ≤ (b:ℝ) ↔ t1 a ≤ (b:ℝ)
    rw [← Int.ceil_le, ← Int.ceil_le, congrFun h3 a]
  · have := congrFun h1 (a, b); simpa using this
lemma same_shift {t0 t1 : Fin n → ℝ} (j : ℤ) (H : SameT (fun i => t0 i + j) (fun i => t1 i + j)) : SameT t0 t1 := by
  let e : ℤ ⊕ Fin n → ℤ ⊕ Fin n := Sum.map (· + j) id
  have k : ∀ (t : Fin n → ℝ) a, pt (fun i => t i + j) (e a) = pt t a + j := fun t a => by
    rcases a with m | i
    · show ((m + j : ℤ) : ℝ) = m + j; push_cast; rfl
    · rfl
  intro a b
  have := H (e a) (e b); simp only [k] at this; simpa using this
end code
/-- a history with variable times -/
def hs {n : ℕ} (w : Word) (us : Fin n → List Unit1 × Bool) (ts : Fin n → ℝ) : History := ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩
lemma hs_ph {n : ℕ} (w us) {t0 t1 : Fin n → ℝ} (H : SameT t0 t1) : hs w us t1 = mpH (ph t0 t1) (hs w us t0) := by
  unfold hs mpH; congr 1
  rw [List.map_ofFn]; congr 1; funext i
  simp only [Function.comp, mpT, ph_ts H]
lemma hs_shift {n : ℕ} (w : Word) (us : Fin n → List Unit1 × Bool) (ts : Fin n → ℝ) (a : Site) (j : ℤ) :
    (hs w us ts).shift a j = hs (fun x => w (x.1 - a.1, x.2 - a.2)) (fun i => ((us i).1.map (Unit1.shift a), (us i).2)) fun i => ts i + j := by
  unfold hs History.shift; congr 1
  rw [List.map_ofFn]; rfl
lemma trS_meas {d n : ℕ} [NeZero d] (t0 : Fin n → ℝ) (ω : Hs d) : Measurable fun t1 : Fin n → ℝ => trS (ph t0 t1) ω := by
  unfold trS
  have m : Measurable fun t1 : Fin n → ℝ => fun i => ph t0 t1 (ω.2 i) := measurable_pi_lambda _ fun i => ph_meas t0 _
  intro B hB
  exact m ((MeasurableSpace.measurableSet_iInf.1 hB) ω.1)
theorem meas_tsumR {α ι : Type*} [MeasurableSpace α] [Countable ι] {f : ι → α → ℝ} (h : ∀ i, Measurable (f i)) : Measurable fun a => ∑' i, f i a := by
  have m := FH.R6.meas_tsum (f := fun i a => (f i a : ℂ)) fun i => Complex.measurable_ofReal.comp (h i)
  have e : (fun a => ∑' i, f i a) = fun a => (∑' i, (f i a : ℂ)).re := funext fun a => by rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [e]; exact Complex.measurable_re.comp m
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}
theorem prefTB_meas {d J : ℕ} [NeZero d] [NeZero J] {k : ℕ} {y : FHG.Fld} {g : ℝ} {c : Cst} {R₀ : ℝ}
    (hp : Ms.PotM (M := pmC d J (Pm' D F q μ m) y.hor) agB c R₀ k (stB D b cst F q μ m d J y.hor g k).1)
    (X : Finset Cell) (w : Word) (mk : FHG.Marks) (n : ℕ) (us : Fin n → List Unit1 × Bool) : Measurable fun ts : Fin n → ℝ => prefTB D b cst F q μ m d J k y g X (hs w us ts) mk := by
  classical
  by_cases hf : fits d J X
  swap
  · have : (fun ts : Fin n → ℝ => prefTB D b cst F q μ m d J k y g X (hs w us ts) mk) = fun _ => 0 := funext fun ts => by unfold prefTB; rw [if_neg hf]; split_ifs <;> rfl
    rw [this]; exact measurable_const
  set a := sA d X with ha
  set j := sT J X with hj
  set X' := FH.shiftCells a j X with hX'
  have hZ : ∀ z ∈ X', 0 ≤ z.2 ∧ z.2 < J := fun z hz => (hf.2 z hz).2
  let w' : Word := fun x => w (x.1 - a.1, x.2 - a.2)
  let us' : Fin n → List Unit1 × Bool := fun i => ((us i).1.map (Unit1.shift a), (us i).2)
  let sh : (Fin n → ℝ) → Fin n → ℝ := fun ts i => ts i + j
  have msh : Measurable sh := measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _
  set M := mrX d J X' (mkS a j mk)
  have fe : ∀ ts, prefTB D b cst F q μ m d J k y g X (hs w us ts) mk = if g = 0 ∧ pinIn X (hs w us ts) then 0 else valB D b cst F q μ m d J k y.hor g (FH.W.cx y) (img d J X) (Shw X' (hs w' us' (sh ts))) M := fun ts => by
    unfold prefTB; rw [if_pos hf, hs_shift]
  simp only [fe]
  have mκ : Measurable fun ts : Fin n → ℝ => cod (sh ts) := cod_meas.comp msh
  refine meas_code mκ fun v => ?_
  by_cases hv : ∃ t0, cod (sh t0) = v
  swap
  · exact ⟨fun _ => 0, measurable_const, fun ts h => absurd ⟨ts, h⟩ hv⟩
  obtain ⟨t0, h0⟩ := hv
  have sm : ∀ ts, cod (sh ts) = v → SameT (sh t0) (sh ts) := fun ts h => cod_same (h0.trans h.symm)
  have pe : ∀ ts, cod (sh ts) = v → (pinIn X (hs w us ts) ↔ pinIn X (hs w us t0)) := fun ts h => by
    have H := same_shift j (sm ts h)
    rw [hs_ph w us H]; exact pin_mp (ph_mono H) (ph_int H) _ _
  by_cases h1 : g = 0 ∧ pinIn X (hs w us t0)
  · exact ⟨fun _ => 0, measurable_const, fun ts h => if_pos ⟨h1.1, (pe ts h).2 h1.2⟩⟩
  have h1' : ∀ ts, cod (sh ts) = v → ¬ (g = 0 ∧ pinIn X (hs w us ts)) := fun ts h h2 => h1 ⟨h2.1, (pe ts h).1 h2.2⟩
  have tp : ∀ s t, SameT (sh s) (sh t) → ∀ ω : HB d J, Shw X' (hs w' us' (sh s)) ω → ∃ ω' : HB d J, ω'.1 = trS (ph (sh s) (sh t)) ω.1 ∧ Shw X' (hs w' us' (sh t)) ω' := fun s t H ω h =>
    ⟨tr _ (ph_mono H) (ph_int H) ω, rfl, by rw [hs_ph w' us' H]; exact shw_tr (ph_mono H) (ph_int H) (ph_surj H) h⟩
  by_cases h2 : ∃ ω : HB d J, Shw X' (hs w' us' (sh t0)) ω
  swap
  · refine ⟨fun _ => 0, measurable_const, fun ts h => ?_⟩
    rw [if_neg (h1' ts h)]; unfold valB; rw [dif_neg]
    rintro ⟨ω, hω⟩
    obtain ⟨ω', -, h3⟩ := tp ts t0 (sameT_symm (sm ts h)) ω hω
    exact h2 ⟨ω', h3⟩
  obtain ⟨ω0, hω⟩ := h2
  let r : (Fin n → ℝ) → Hs d := fun ts => if cod (sh ts) = v then trS (ph (sh t0) (sh ts)) ω0.1 else ω0.1
  have rc : ∀ ts, Can J (r ts) := fun ts => by
    show Can J (if _ then _ else _)
    split_ifs with h
    · exact can_tr (ph_mono (sm ts h)) (ph_int (sm ts h)) ω0.2
    · exact ω0.2
  have mr : Measurable fun ts => (⟨r ts, rc ts⟩ : HB d J) := Measurable.subtype_mk (Measurable.ite (mκ (measurableSet_singleton v)) ((trS_meas _ _).comp msh) measurable_const)
  refine ⟨fun ts => ∑' i : (stB D b cst F q μ m d J y.hor g k).1.ι, if hul (d := d) (J := J) ((stB D b cst F q μ m d J y.hor g k).1.sup i) = img d J X then ((stB D b cst F q μ m d J y.hor g k).1.val i ⟨r ts, rc ts⟩ M (FH.W.cx y)).re else 0, ?_, fun ts h => ?_⟩
  · refine meas_tsumR fun i => ?_
    split_ifs
    · exact Complex.measurable_re.comp (((hp i).2.2.2.2 M (FH.W.cx y)).comp mr)
    · exact measurable_const
  · obtain ⟨ω', e1, h3⟩ := tp t0 ts (sm ts h) ω0 hω
    have e2 : (⟨r ts, rc ts⟩ : HB d J) = ω' := Subtype.ext ((if_pos h).trans e1.symm)
    rw [if_neg (h1' ts h)]; unfold valB
    have hw : ∃ ω : HB d J, Shw X' (hs w' us' (sh ts)) ω := ⟨ω', h3⟩
    rw [dif_pos hw]
    refine tsum_congr fun i => ?_
    split_ifs with hu
    · refine congrArg Complex.re ?_
      rw [e2]
      exact (hp i).2.2.1 (hw.choose, M) (ω', M) _ ⟨shw_agr hZ hw.choose_spec h3 hu, rfl⟩
    · rfl
end FH.SY
#print axioms FH.SY.prefTB_meas
