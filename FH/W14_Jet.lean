/-
FH.W14_Jet. A holomorphic function `φ` of four probe strengths and a jet `A` match at the coordinates `x : Fin 4 → α`
(slot `i` carries the coordinate `x i`) if the mixed derivatives of `φ` at 0 are the coefficients of `A` (`Tj`).
The relation respects products, sums, exponentials, quotients and dominated integrals and series. No axioms, no `sorry`.
-/
import FH.W14_Tay
import FH.C86Z_Ratio
import FH.W13_Compat
import FH.ML.Analysis_Complex_RemovableSingularity
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14
open Classical FH.C FH.W13 FH.W13.Slot FH.C86Z

/-! ## the remainder of the exponential -/
theorem div1 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ} {C : ℝ} (hb : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ C * ‖z‖ ^ (n + 1)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, f z = z * g z) ∧ ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ C * ‖z‖ ^ n := by
  have f0 : f 0 = 0 := by have := hb 0 (by simp); simpa using this
  have hg : Differentiable ℂ (dslope f 0) := by
    rw [← differentiableOn_univ]; exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn
  have e : ∀ z, f z = z * dslope f 0 z := fun z => by have := sub_smul_dslope f 0 z; simp [f0] at this; exact this.symm
  have b1 : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → ‖dslope f 0 z‖ ≤ C * ‖z‖ ^ n := fun z hz h1 => by
    have := hb z h1
    rw [e, norm_mul, pow_succ] at this
    have p : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine le_of_mul_le_mul_left (this.trans (le_of_eq (by ring))) p
  refine ⟨dslope f 0, hg, e, fun z h1 => ?_⟩
  by_cases hz : z = 0
  · subst hz
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] (0:ℂ)) ((hg.continuous.norm.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((continuous_const.mul (continuous_norm.pow n)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    have : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ < 1 := nhdsWithin_le_nhds (by simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0:ℂ) one_pos)
    filter_upwards [this, self_mem_nhdsWithin] with z h1 h2 using b1 z h2 h1.le
  · exact b1 z hz h1
theorem exp_rem : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, Complex.exp z = (24:ℂ)⁻¹ * (24 + 24 * z + 12 * z ^ 2 + 4 * z ^ 3 + z ^ 4) + z ^ 5 * h z := by
  have d0 : Differentiable ℂ fun z : ℂ => Complex.exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ) :=
    Complex.differentiable_exp.sub (Differentiable.fun_sum fun m _ => (differentiable_id.pow m).div_const _)
  obtain ⟨g1, d1, e1, b1⟩ := div1 (n := 4) d0 fun z hz => by
    have := Complex.exp_bound hz (n := 5) (by norm_num); rw [mul_comm] at this; exact this
  obtain ⟨g2, d2, e2, b2⟩ := div1 (n := 3) d1 b1
  obtain ⟨g3, d3, e3, b3⟩ := div1 (n := 2) d2 b2
  obtain ⟨g4, d4, e4, b4⟩ := div1 (n := 1) d3 b3
  obtain ⟨g5, d5, e5, -⟩ := div1 (n := 0) d4 (by simpa using b4)
  refine ⟨g5, d5, fun z => ?_⟩
  have h := e1 z
  rw [e2, e3, e4, e5] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linear_combination h

/-! ## masks -/
variable {α : Type} (x : Fin 4 → α)
def mask (s : Finset (Fin 4)) : Slot α := fun i => if i ∈ s then some (x i) else none
@[simp] theorem supp_mask (s) : supp (mask x s) = s := by ext i; simp [mask]
@[simp] theorem mask_empty : mask x ∅ = vacant := by funext i; simp [mask, vacant]
theorem mask_vac {s} : mask x s = vacant ↔ s = ∅ := by rw [← supp_eq_empty, supp_mask]
/-- every slot pattern is a mask, if there is a coordinate -/
theorem mask_all [Nonempty α] (u : Slot α) : ∃ x : Fin 4 → α, mask x (supp u) = u := by
  refine ⟨fun i => (u i).getD (Classical.arbitrary α), funext fun i => ?_⟩
  unfold mask; cases h : u i <;> simp [h]
variable [Fintype α] {x}
theorem pull_mul (A B : Jet α) (s) : (A * B : Jet α) (mask x s) = ∑ t ∈ s.powerset, A (mask x t) * B (mask x (s \ t)) := by
  rw [Jet.prod_cf, ← Finset.sum_product', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun t _ => (mask x t, mask x (s \ t))) (fun t ht => ?_) (fun t _ t' _ h => ?_) (fun p hp => ?_) fun t _ => rfl
  · have ht := Finset.mem_powerset.1 ht
    refine Finset.mem_filter.2 ⟨by simp, fun i => ?_, funext fun i => ?_⟩
    · by_cases h : i ∈ t <;> simp [mask, h]
    · by_cases h : i ∈ t
      · simp [mask, Slot.merge, h, ht h]
      · by_cases h' : i ∈ s <;> simp [mask, Slot.merge, h, h']
  · have := congrArg (fun p : Slot α × Slot α => supp p.1) h; simpa using this
  · obtain ⟨u, v⟩ := p
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
    dsimp only at h1 h2
    have hs : supp u ∪ supp v = s := by rw [← supp_merge, h2, supp_mask]
    have hd := sep_disj h1
    have eu : mask x (supp u) = u := funext fun i => by
      have := congrFun h2 i
      unfold mask at *; unfold Slot.merge at this
      cases h : u i with
      | none => simp [h]
      | some a =>
        have : i ∈ s := hs ▸ Finset.mem_union_left _ (by simp [h])
        simp_all
    have ev : mask x (supp v) = v := funext fun i => by
      have := congrFun h2 i
      unfold mask at *; unfold Slot.merge at this
      cases h : v i with
      | none => simp [h]
      | some a =>
        have : i ∈ s := hs ▸ Finset.mem_union_right _ (by simp [h])
        have : u i = none := (h1 i).resolve_right (by simp [h])
        simp_all
    refine ⟨supp u, Finset.mem_powerset.2 (hs ▸ Finset.subset_union_left), ?_⟩
    have : s \ supp u = supp v := by rw [← hs, Finset.union_sdiff_cancel_left hd]
    show (mask x (supp u), mask x (s \ supp u)) = (u, v)
    rw [this, eu, ev]

/-! ## the relation -/
variable (x) in
structure Tj (r : ℝ) (φ : Fld → ℂ) (A : Jet α) : Prop where
  hol : Hol r φ
  cf : ∀ s, D s φ 0 = A (mask x s)
variable {r : ℝ} {φ ψ : Fld → ℂ} {A B : Jet α}
theorem D_nil (φ : Fld → ℂ) : D ∅ φ = φ := by simp [D, op]
theorem Tj.val (h : Tj x r φ A) : A vacant = φ 0 := by have := h.cf ∅; rw [D_nil, mask_empty] at this; exact this.symm
theorem Tj.congr (h0 : 0 < r) (h : Tj x r φ A) (e : Set.EqOn φ ψ (Bl r)) : Tj x r ψ A :=
  ⟨h.hol.congr e.symm, fun s => (D_congr h.hol e s (Metric.mem_ball_self h0)).symm.trans (h.cf s)⟩
theorem Tj.mono {r' : ℝ} (hr : r' ≤ r) (h : Tj x r φ A) : Tj x r' φ A := ⟨shrink hr h.hol, h.cf⟩
theorem Tj.mul (h0 : 0 < r) (h : Tj x r φ A) (k : Tj x r ψ B) : Tj x r (fun y => φ y * ψ y) (A * B) :=
  ⟨h.hol.mul k.hol, fun s => by rw [D_mul h.hol k.hol s (Metric.mem_ball_self h0), pull_mul]; exact Finset.sum_congr rfl fun t _ => by rw [h.cf, k.cf]⟩
theorem Tj.const (h0 : 0 < r) (a : ℂ) : Tj x r (fun _ => a) (Jet.base a) :=
  ⟨hol_const a, fun s => by rw [D_const a s (Metric.mem_ball_self h0)]; simp [mask_vac]⟩
theorem Tj.sum (h0 : 0 < r) {ι : Type*} (S : Finset ι) {f : ι → Fld → ℂ} {A : ι → Jet α} (h : ∀ a ∈ S, Tj x r (f a) (A a)) : Tj x r (fun y => ∑ a ∈ S, f a y) (∑ a ∈ S, A a) :=
  ⟨Hol.sum S fun a ha => (h a ha).hol, fun s => by rw [D_sum S (fun a ha => (h a ha).hol) s (Metric.mem_ball_self h0), Jet.sum_cf]; exact Finset.sum_congr rfl fun a ha => (h a ha).cf s⟩
theorem Tj.zero (h0 : 0 < r) : Tj x r (fun _ => 0) (0 : Jet α) := by simpa using Tj.sum (x := x) h0 (∅ : Finset ℕ) (f := fun _ _ => 0) (A := fun _ => 0) (by simp)
theorem Tj.one (h0 : 0 < r) : Tj x r (fun _ => 1) (1 : Jet α) := Tj.const h0 1
theorem Tj.add (h0 : 0 < r) (h : Tj x r φ A) (k : Tj x r ψ B) : Tj x r (fun y => φ y + ψ y) (A + B) := by
  have := Tj.sum (x := x) h0 (Finset.univ : Finset Bool) (f := fun b => if b then φ else ψ) (A := fun b => if b then A else B) (fun b _ => by cases b; exacts [k, h])
  simpa using this
theorem Tj.smul (h0 : 0 < r) (a : ℂ) (h : Tj x r φ A) : Tj x r (fun y => a * φ y) (Jet.base a * A) := (Tj.const h0 a).mul h0 h
theorem Tj.neg (h0 : 0 < r) (h : Tj x r φ A) : Tj x r (fun y => -φ y) (-A) := by
  have e : (-A : Jet α) = Jet.base (-1) * A := by ext u; rw [Jet.base_mul]; simp
  rw [e]; exact (h.smul h0 (-1)).congr h0 fun y _ => by simp
theorem Tj.sub (h0 : 0 < r) (h : Tj x r φ A) (k : Tj x r ψ B) : Tj x r (fun y => φ y - ψ y) (A - B) := by
  rw [sub_eq_add_neg]; exact (h.add h0 (k.neg h0)).congr h0 fun y _ => (sub_eq_add_neg _ _).symm
theorem Tj.pow (h0 : 0 < r) (h : Tj x r φ A) (n : ℕ) : Tj x r (fun y => φ y ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using Tj.one h0
  | succ n ih => simpa only [pow_succ] using ih.mul h0 h
theorem Tj.prod (h0 : 0 < r) {ι : Type*} (S : Finset ι) {f : ι → Fld → ℂ} {A : ι → Jet α} (h : ∀ a ∈ S, Tj x r (f a) (A a)) : Tj x r (fun y => ∏ a ∈ S, f a y) (∏ a ∈ S, A a) := by
  induction S using Finset.induction_on with
  | empty => simpa using Tj.one h0
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul h0 (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- a jet that belongs to a given function -/
def ofF (φ : Fld → ℂ) : Jet α := fun u => D (supp u) φ 0
theorem Tj.of (h : Hol r φ) : Tj x r φ (ofF φ : Jet α) := ⟨h, fun s => by simp [ofF]⟩
theorem Tj.exp (h0 : 0 < r) (h : Tj x r φ A) : Tj x r (fun y => Complex.exp (φ y)) (Jet.expJ A) := by
  obtain ⟨g, dg, eg⟩ := exp_rem
  have p : Tj x r (fun y => φ y - φ 0) (Jet.part A) := by unfold Jet.part; rw [h.val]; exact h.sub h0 (Tj.const h0 _)
  have cc : ∀ (n : ℕ) [n.AtLeastTwo], Tj x r (fun _ => (OfNat.ofNat n : ℂ)) (OfNat.ofNat n : Jet α) := fun n _ => by
    have := Tj.const (x := x) h0 (α := α) (OfNat.ofNat n : ℂ)
    have e : (Jet.base (OfNat.ofNat n : ℂ) : Jet α) = OfNat.ofNat n := map_ofNat (Jet.scalar (α := α)) n
    rwa [e] at this
  have t : Tj x r (fun y => (24:ℂ)⁻¹ * (24 + 24 * (φ y - φ 0) + 12 * (φ y - φ 0) ^ 2 + 4 * (φ y - φ 0) ^ 3 + (φ y - φ 0) ^ 4)) (Jet.taylor (Jet.part A)) := by
    unfold Jet.taylor Jet.numerator
    exact Tj.smul h0 _ ((((((cc 24).add h0 ((cc 24).mul h0 p)).add h0 ((cc 12).mul h0 (p.pow h0 2))).add h0 ((cc 4).mul h0 (p.pow h0 3))).add h0 (p.pow h0 4)))
  have rm : Tj x r (fun y => (φ y - φ 0) ^ 5 * g (φ y - φ 0)) (0 : Jet α) := by
    have z : Jet.part A ^ 5 = 0 := by simpa using Jet.mixed_high (Jet.part_vacant A) (Jet.part_vacant A) 5 0 (by norm_num)
    have := (p.pow h0 5).mul h0 (Tj.of (x := x) (α := α) (φ := fun y => g (φ y - φ 0)) (dg.comp_differentiableOn p.hol))
    rwa [z, zero_mul] at this
  have := Tj.smul h0 (Complex.exp (φ 0)) (t.add h0 rm)
  rw [add_zero] at this
  unfold Jet.expJ; rw [h.val]
  exact this.congr h0 fun y _ => by rw [← eg, ← Complex.exp_add]; congr 1; ring
theorem Tj.expZ (h0 : 0 < r) (h : Tj x r φ A) : Tj x r (fun y => Complex.exp (φ y)) (FH.C86Z.expJ A) := by rw [Jet.exp_eq]; exact h.exp h0
theorem Tj.inv (h0 : 0 < r) (h : Tj x r φ A) (n0 : φ 0 ≠ 0) (hi : Hol r fun y => (φ y)⁻¹) (hn : ∀ y ∈ Bl r, φ y ≠ 0) : Tj x r (fun y => (φ y)⁻¹) (invJ A) := by
  refine ⟨hi, fun s => ?_⟩
  have a := Tj.of (x := x) (α := α) hi
  have nz : Jet.zeroProbe A ≠ 0 := by show A vacant ≠ 0; rw [h.val]; exact n0
  have b : Tj x r (fun _ => 1) (ofF (fun y => (φ y)⁻¹) * A : Jet α) := (a.mul h0 h).congr h0 fun y hy => inv_mul_cancel₀ (hn y hy)
  have c := (Tj.one (x := x) (α := α) h0)
  have e : (ofF (fun y => (φ y)⁻¹) : Jet α) = (ofF (fun y => (φ y)⁻¹) * A) * invJ A := by rw [mul_assoc, mul_invJ nz, mul_one]
  rw [a.cf, e, pull_mul]
  conv_rhs => rw [← one_mul (invJ A), pull_mul]
  exact Finset.sum_congr rfl fun t _ => by rw [← b.cf, ← c.cf]
/-- a linear form in the strengths -/
theorem Tj.lin (h0 : 0 < r) (f : α → ℂ) : Tj x r (fun y => ∑ i, y i * f (x i)) (linear f) := by
  have c : ∀ i, Hol r fun y : Fld => y i := fun i => (differentiable_apply i).differentiableOn
  refine ⟨Hol.sum _ fun i _ => (c i).mul (hol_const _), fun s => ?_⟩
  have z : (0:Fld) ∈ Bl r := Metric.mem_ball_self h0
  rw [D_sum _ (fun i _ => (c i).mul (hol_const _)) s z]
  have e : ∀ i, D s (fun y : Fld => y i * f (x i)) 0 = if s = {i} then f (x i) else 0 := fun i => by
    rw [D_mul (c i) (hol_const _) s z]
    dsimp only
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_powerset.2 subset_rfl) fun t ht hts => ?_]
    · rw [D_co, D_const _ _ z]; simp
    · have : s \ t ≠ ∅ := fun h => hts (Finset.Subset.antisymm (Finset.mem_powerset.1 ht) (Finset.sdiff_eq_empty_iff_subset.1 h))
      rw [D_const _ _ z, if_neg this, mul_zero]
  simp only [e]
  unfold linear
  rw [Jet.sum_cf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Jet.sum_cf]
  unfold atom
  have k : ∀ a, (Function.update vacant i (some a) = mask x s) ↔ s = {i} ∧ a = x i := fun a => by
    constructor
    · intro h
      have h1 := congrArg supp h
      rw [supp_mask] at h1
      have h2 : s = {i} := by
        rw [← h1]; ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, vacant, hj]
      refine ⟨h2, ?_⟩
      have := congrFun h i
      simpa [mask, h2] using this
    · rintro ⟨rfl, rfl⟩
      funext j; by_cases hj : j = i
      · subst hj; simp [mask]
      · simp [mask, Function.update_of_ne hj, vacant, hj]
  simp only [k]
  by_cases hs : s = {i}
  · simp [hs]
  · simp [hs]

section int
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Fld → ℂ} {b : Ω → ℝ} {J : Ω → Jet α}
/-- **a dominated integral** -/
theorem Tj.int (h0 : 0 < r) (hd : ∀ᵐ ω ∂μ, Tj x r (F ω) (J ω)) (hm : ∀ y ∈ Bl r, AEStronglyMeasurable (fun ω => F ω y) μ) (hb : ∀ᵐ ω ∂μ, ∀ y ∈ Bl r, ‖F ω y‖ ≤ b ω) (hi : Integrable b μ) :
    Tj x r (fun y => ∫ ω, F ω y ∂μ) (intJ μ J) ∧ ∀ s, Integrable (fun ω => J ω (mask x s)) μ := by
  have h := D_int h0 (hd.mono fun ω h => h.hol) hm hb hi
  have e : ∀ s, (fun ω => D s (F ω) 0) =ᵐ[μ] fun ω => J ω (mask x s) := fun s => hd.mono fun ω h => h.cf s
  exact ⟨⟨(h ∅).1, fun s => (h s).2.1.trans (integral_congr_ae (e s))⟩, fun s => (integrable_congr (e s)).1 (h s).2.2⟩
end int
/-- **a dominated series** -/
theorem Tj.tsum (h0 : 0 < r) {ι : Type*} [Countable ι] {F : ι → Fld → ℂ} {b : ι → ℝ} {J : ι → Jet α} (hd : ∀ i, Tj x r (F i) (J i)) (hb : ∀ i, ∀ y ∈ Bl r, ‖F i y‖ ≤ b i) (hi : Summable b) :
    Tj x r (fun y => ∑' i, F i y) (sumJ J) ∧ ∀ s, Summable fun i => J i (mask x s) := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have b0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (hb i 0 (Metric.mem_ball_self h0))
  have ib : Integrable b (Measure.count : Measure ι) := integrable_count_iff.2 (by simpa [Real.norm_of_nonneg (b0 _)] using hi)
  have h := Tj.int (μ := (Measure.count : Measure ι)) h0 (ae_of_all _ hd) (fun y _ => (measurable_of_countable _).aestronglyMeasurable) (ae_of_all _ hb) ib
  have sF : ∀ y ∈ Bl r, Summable fun i => F i y := fun y hy => Summable.of_norm_bounded hi fun i => hb i y hy
  have i1 : ∀ f : ι → ℂ, Integrable f Measure.count → ∫ i, f i ∂Measure.count = ∑' i, f i := fun f hf => by
    simpa using integral_countable' hf
  have sJ : ∀ s, Summable fun i => J i (mask x s) := fun s => (integrable_count_iff.1 (h.2 s)).of_norm
  refine ⟨⟨h.1.hol.congr fun y hy => (i1 _ (integrable_count_iff.2 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i y hy) hi))).symm, fun s => ?_⟩, sJ⟩
  have := h.1.cf s
  rw [D_congr h.1.hol (fun y hy => i1 _ (integrable_count_iff.2 (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i y hy) hi))) s (Metric.mem_ball_self h0)] at this
  rw [this]; exact i1 _ (h.2 s)
/-- the jet of the coefficients is determined by the function -/
theorem Tj.uniq [Nonempty α] (h : ∀ x : Fin 4 → α, ∃ r > 0, ∃ φ, Tj x r φ A ∧ Tj x r φ B) : A = B := by
  ext u
  obtain ⟨x, hx⟩ := mask_all u
  obtain ⟨r, -, φ, a, b⟩ := h x
  rw [← hx, ← a.cf, ← b.cf]
#print axioms Tj.exp
#print axioms Tj.inv
#print axioms Tj.lin
#print axioms Tj.int
#print axioms Tj.tsum
#print axioms Tj.uniq
end FH.W14
