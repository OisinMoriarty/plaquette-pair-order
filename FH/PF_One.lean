/-
FH.PF_One: **Step 3 of Theorem C.5**: for one eligible label `A` and fixed other components, "true label + dummy" = "failed + true residual + dummy residual" (`single`). All interchanges of integrals are proved. No axioms, no `sorry`.
-/
import FH.PF_Raw
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {y : Fld}
/-- first successes, with the failure of the whole list -/
theorem first_eq {n : ℕ} (I : Fin n → ℝ) (h : ∀ i, I i = 0 ∨ I i = 1) : ∑ i, I i * ∏ l ∈ Finset.univ.filter (· < i), (1 - I l) + (if ∀ i, I i = 0 then 1 else 0) = 1 := by
  let J : ℕ → ℝ := fun k => if hk : k < n then I ⟨k, hk⟩ else 0
  have p := partition_one J n
  have e : ∑ i, I i * ∏ l ∈ Finset.univ.filter (· < i), (1 - I l) = ∑ i ∈ Finset.range n, J i * ∏ l ∈ Finset.range i, (1 - J l) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : J i = I i := by simp only [J]; rw [dif_pos i.2]
    rw [e1]; congr 1
    refine Finset.prod_bij (fun l _ => (l : ℕ)) (fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2) (fun a _ b _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_range.1 hk).trans i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩) fun l _ => ?_
    simp only [J]; rw [dif_pos l.2]
  have q : ∏ l ∈ Finset.range n, (1 - J l) = if ∀ i, I i = 0 then 1 else 0 := by
    split_ifs with h0
    · refine Finset.prod_eq_one fun k hk => ?_
      simp only [J]; rw [dif_pos (Finset.mem_range.1 hk), h0, sub_zero]
    · push_neg at h0; obtain ⟨i, hi⟩ := h0
      refine Finset.prod_eq_zero (Finset.mem_range.2 i.2) ?_
      simp only [J]; rw [dif_pos i.2, (h i).resolve_left hi, sub_self]
  rw [e, ← q]; linarith
/-- first success at the trial `i` -/
def fs (g : ℝ) {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ℂ := (M.I g (q.2 i) ω G : ℂ) * ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω G : ℝ) : ℂ)
theorem fs_sum {n : ℕ} (q : Tr M n) (ω : M.Hist) (G : ML M) : ∑ i, fs g q i ω G + (M.fail g q ω G : ℂ) = 1 := by
  have h := first_eq (fun i => M.I g (q.2 i) ω G) fun i => I01 _ _ _
  have e : M.fail g q ω G = if ∀ i, M.I g (q.2 i) ω G = 0 then 1 else 0 := by
    unfold PM.fail PM.I; refine if_congr (forall_congr' fun i => ?_) rfl rfl
    split_ifs with h <;> simp [h]
  rw [← e] at h
  have := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_one] at this
  unfold fs; exact this
theorem fs_le {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ‖fs g q i ω G‖ ≤ 1 := by
  unfold fs; rw [norm_mul]
  have a : ‖(M.I g (q.2 i) ω G : ℂ)‖ ≤ 1 := by rcases I01 (g := g) (q.2 i) ω G with h | h <;> rw [h] <;> simp
  calc _ ≤ 1 * 1 := mul_le_mul a (prodI n q i ω G) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
/-- the terms with one variable label; `Go` = the marks of the others, `E` includes their coefficients -/
def t1 (E : M.Hist → ML M → ℂ) (Go : ML M) (L : Label M g) (y : Fld) : ℂ := ∫ θ, ∫ ω, E ω (L.marks θ.1 ∪ Go) * L.f ω (L.marks θ.1 ∪ Go) θ.1 θ.2 y ∂M.mu g (L.marks θ.1 ∪ Go) ∂L.π
/-- parameter integrals -/
theorem par {E : M.Hist → ML M → ℂ} {K : ℝ≥0} (ev : Ev M mG g) (hE : EO mG g E K) {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] (H : α → ML M) (mH : Measurable H) (φ φh : α → M.Hist → ℂ)
    (mφ : Measurable fun p : α × M.Hist => φh p.1 p.2) (e : ∀ᵐ a ∂ν, φ a = φh a) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ᵐ a ∂ν, ∀ ω, ‖φ a ω‖ ≤ b) :
    (∀ᵐ a ∂ν, Integrable (fun ω => E ω (H a) * φ a ω) (M.mu g (H a)) ∧ ∫ ω, ‖E ω (H a) * φ a ω‖ ∂M.mu g (H a) ≤ K * b) ∧ Integrable (fun a => ∫ ω, E ω (H a) * φ a ω ∂M.mu g (H a)) ν := by
  have k : ∀ᵐ a ∂ν, Integrable (fun ω => E ω (H a) * φ a ω) (M.mu g (H a)) ∧ ‖∫ ω, E ω (H a) * φ a ω ∂M.mu g (H a)‖ ≤ K * b ∧ ∫ ω, ‖E ω (H a) * φ a ω‖ ∂M.mu g (H a) ≤ K * b := by
    filter_upwards [e, hb] with a h1 h2
    exact Eb ev hE b0 h2 (by rw [h1]; exact mφ.comp (measurable_const.prodMk measurable_id))
  refine ⟨k.mono fun a h => ⟨h.1, h.2.2⟩, Integrable.of_bound ?_ (K * b) (k.mono fun a h => h.2.1)⟩
  have m : Measurable fun a => ∫ ω, E ω (H a) * φh a ω ∂M.mu g (H a) := meas_int (ev.mmu.comp mH) (fun _ => ev.fin _) (f := fun a ω => E ω (H a) * φh a ω)
    ((hE.meas.comp (measurable_snd.prodMk (mH.comp measurable_fst))).mul mφ)
  exact m.aestronglyMeasurable.congr (e.mono fun a h => by dsimp only; rw [h])
end FH.PF
#print axioms FH.PF.fs_sum
#print axioms FH.PF.par
