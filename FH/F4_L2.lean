/-
FH.F4_L2: the L2 bound of a kernel with prescribed one-time actions: if the form of the generator (diagonal rate `v` plus nonnegative rates of partial injections) is at most `Λ`, then the kernel is entrywise
at most a matrix of norm `e^{Λ·length}`, whatever the prescribed actions are. No axioms, no `sorry`.
-/
import FH.F4_Path
import FH.HX_UF
import FH.HX_WQ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.F4
open FH FH.HX.Sh FH.HX.Cu FH.BR
local notation "er" => ENNReal.ofReal
/-! ## Abstract generator -/
section gen
variable {X ι : Type} [Fintype X] [DecidableEq X]
abbrev Eu (X : Type) := EuclideanSpace ℝ X
/-- `f` at `o`, zero at `none` -/
def opt (f : X → ℝ) (o : Option X) : ℝ := match o with | some x => f x | none => 0
theorem opt_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (o) : 0 ≤ opt f o := by unfold opt; split; exacts [h _, le_rfl]
theorem opt_add (f g : X → ℝ) (o) : opt (fun x => f x + g x) o = opt f o + opt g o := by unfold opt; split <;> simp
theorem opt_smul (c : ℝ) (f : X → ℝ) (o) : opt (fun x => c * f x) o = c * opt f o := by unfold opt; split <;> simp
/-- the operator `f ↦ v f + ∑ k_e f∘m_e` -/
def gn (v : X → ℝ) (I : Finset ι) (k : ι → ℝ) (m : ι → X → Option X) : Eu X →L[ℝ] Eu X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun x => v x * f x + ∑ e ∈ I, k e * opt f (m e x)
      map_add' := fun f g => by
        ext x; show v x * (f x + g x) + ∑ e ∈ I, k e * opt (fun x => f x + g x) (m e x) = (v x * f x + ∑ e ∈ I, k e * opt f (m e x)) + (v x * g x + ∑ e ∈ I, k e * opt g (m e x))
        simp only [opt_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c f => by
        ext x; show v x * (c * f x) + ∑ e ∈ I, k e * opt (fun x => c * f x) (m e x) = c * (v x * f x + ∑ e ∈ I, k e * opt f (m e x))
        simp only [opt_smul, mul_add, Finset.mul_sum]; congr 1; · ring
        exact Finset.sum_congr rfl fun e _ => by ring }
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
theorem gn_ap (f : Eu X) (x : X) : gn v I k m f x = v x * f x + ∑ e ∈ I, k e * opt f (m e x) := rfl
/-- one action: `f ↦ f∘m` -/
def ua (m : X → Option X) : Eu X →L[ℝ] Eu X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 fun x => opt f (m x)
      map_add' := fun f g => by ext x; exact opt_add _ _ _
      map_smul' := fun c f => by ext x; exact opt_smul _ _ _ }
theorem ua_ap (m : X → Option X) (f : Eu X) (x) : ua m f x = opt f (m x) := rfl
def Pinj (m : X → Option X) : Prop := ∀ x y z, m x = some z → m y = some z → x = y
theorem ua_norm {m : X → Option X} (h : Pinj m) (f : Eu X) : ‖ua m f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have e : ∀ x, ‖ua m f x‖ ^ 2 = ∑ z, if m x = some z then ‖f z‖ ^ 2 else 0 := fun x => by
    rw [ua_ap]; unfold opt
    cases m x with
    | none => simp
    | some z => simp
  simp only [e]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : ∃ x, m x = some z
  · obtain ⟨x, hx⟩ := hz
    rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun h' => hy (h _ _ _ h' hx)) (by simp), if_pos hx]
  · rw [Finset.sum_eq_zero fun x _ => if_neg fun h' => hz ⟨x, h'⟩]; positivity
/-- a coordinate -/
def cd (x : X) : Eu X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- the semigroup -/
def sg (M : Eu X →L[ℝ] Eu X) (t : ℝ) : Eu X →L[ℝ] Eu X := NormedSpace.exp ℝ (t • M)
theorem sg_zero (M : Eu X →L[ℝ] Eu X) : sg M 0 = 1 := by unfold sg; rw [show (0:ℝ) • M = 0 from zero_smul ℝ M, NormedSpace.exp_zero]
theorem sg_der (M : Eu X →L[ℝ] Eu X) (f : Eu X) (t : ℝ) : HasDerivAt (fun t => sg M t f) (M (sg M t f)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t
  have := h.clm_apply (hasDerivAt_const t f)
  simpa [sg] using this
theorem nsq {g : ℝ → Eu X} {g' : Eu X} {t : ℝ} (h : HasDerivAt g g' t) : HasDerivAt (fun t => ‖g t‖ ^ 2) (2 * Inner.inner ℝ (g t) g') t := by
  have e : ∀ x, HasDerivAt (fun t => ‖g t x‖ ^ 2) (2 * (g t x * g' x)) t := fun x => by
    have h1 : HasDerivAt (fun t => g t x) (g' x) t := (cd x).hasFDerivAt.comp_hasDerivAt t h
    have := h1.mul h1
    simp only [Real.norm_eq_abs, sq_abs]
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_); show g s x ^ 2 = g s x * g s x; ring
  have := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => e x
  simp only [EuclideanSpace.norm_sq_eq]
  refine this.congr_deriv ?_
  rw [← Finset.mul_sum, PiLp.inner_apply]; congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [real_inner_eq_re_inner, RCLike.inner_apply]; simp; ring
theorem sg_norm {M : Eu X →L[ℝ] Eu X} {Λ : ℝ} (h : ∀ f, Inner.inner ℝ f (M f) ≤ Λ * ‖f‖ ^ 2) {t : ℝ} (ht : 0 ≤ t) (f : Eu X) : ‖sg M t f‖ ≤ Real.exp (Λ * t) * ‖f‖ := by
  let φ : ℝ → ℝ := fun t => Real.exp (-(2 * Λ) * t) * ‖sg M t f‖ ^ 2
  have hf : ∀ t, HasDerivAt φ (Real.exp (-(2 * Λ) * t) * (-(2 * Λ)) * ‖sg M t f‖ ^ 2 + Real.exp (-(2 * Λ) * t) * (2 * Inner.inner ℝ (sg M t f) (M (sg M t f)))) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => Real.exp (-(2 * Λ) * t)) (Real.exp (-(2 * Λ) * t) * (-(2 * Λ))) t := by
      have := ((hasDerivAt_id t).const_mul (-(2 * Λ))).exp; simpa using this
    exact a.mul (nsq (sg_der M f t))
  have an : Antitone φ := antitone_of_deriv_nonpos (fun t => (hf t).differentiableAt) fun t => by
    rw [(hf t).deriv]; have := h (sg M t f); have p := Real.exp_pos (-(2 * Λ) * t)
    nlinarith [mul_le_mul_of_nonneg_left this p.le]
  have k := an ht
  have k0 : φ 0 = ‖f‖ ^ 2 := by show Real.exp (-(2 * Λ) * 0) * ‖sg M 0 f‖ ^ 2 = _; rw [sg_zero]; simp
  rw [k0] at k
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Λ * t) = 2 * Λ * t by push_cast; ring]
  calc _ = Real.exp (2 * Λ * t) * (Real.exp (-(2 * Λ) * t) * ‖sg M t f‖ ^ 2) := by rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left k (Real.exp_pos _).le
/-- positivity -/
theorem exp_nn {A : Eu X →L[ℝ] Eu X} (h : ∀ f : Eu X, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ A f x) (f : Eu X) (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ NormedSpace.exp ℝ A f x := by
  have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).mapL (ContinuousLinearMap.apply ℝ (Eu X) f)
  have h2 := h1.mapL (cd x)
  refine h2.nonneg fun n => ?_
  have p : ∀ n : ℕ, ∀ x, 0 ≤ (A ^ n) f x := fun n => by
    induction n with
    | zero => simpa using hf
    | succ n ih => intro x; rw [pow_succ']; exact h _ ih x
  rw [NormedSpace.expSeries_apply_eq]
  show 0 ≤ ((n.factorial : ℝ)⁻¹) * ((A ^ n) f x)
  exact mul_nonneg (by positivity) (p n x)
theorem sg_nn (hk : ∀ e ∈ I, 0 ≤ k e) {t : ℝ} (ht : 0 ≤ t) (f : Eu X) (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ sg (gn v I k m) t f x := by
  let c : ℝ := ∑ x, |v x|
  have e : t • gn v I k m = (-(t * c)) • (1 : Eu X →L[ℝ] Eu X) + t • (gn v I k m + c • 1) := by
    ext g y
    show t * gn v I k m g y = -(t * c) * g y + t * (gn v I k m g y + c * g y); ring
  unfold sg
  have cm : Commute ((-(t * c)) • (1 : Eu X →L[ℝ] Eu X)) (t • (gn v I k m + c • 1)) := by
    show _ * _ = _ * _
    ext g y; show -(t * c) * (t • (gn v I k m + c • (1 : Eu X →L[ℝ] Eu X))) g y = (t • (gn v I k m + c • (1 : Eu X →L[ℝ] Eu X))) ((-(t * c)) • g) y
    rw [map_smul]; rfl
  rw [e, NormedSpace.exp_add_of_commute cm]
  have e1 : NormedSpace.exp ℝ ((-(t * c)) • (1 : Eu X →L[ℝ] Eu X)) = Real.exp (-(t * c)) • 1 := by
    have := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Eu X →L[ℝ] Eu X) (-(t * c))
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at this
    rw [← this, Real.exp_eq_exp_ℝ]
  rw [e1]
  show 0 ≤ Real.exp (-(t * c)) * NormedSpace.exp ℝ (t • (gn v I k m + c • (1 : Eu X →L[ℝ] Eu X))) f x
  refine mul_nonneg (Real.exp_pos _).le (exp_nn (fun g hg y => ?_) f hf x)
  show 0 ≤ t * ((v y * g y + ∑ e ∈ I, k e * opt g (m e y)) + c * g y)
  have : 0 ≤ v y + c := by have := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y); have := neg_abs_le (v y); simp only [c]; linarith
  have := mul_nonneg this (hg y)
  have := Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (opt_nn hg (m e y))
  exact mul_nonneg ht (by linarith)
/-- **Duhamel** at a point -/
theorem duha (hk : ∀ e ∈ I, 0 ≤ k e) {a c : ℝ} (hac : a ≤ c) (f : Eu X) (hf : ∀ x, 0 ≤ f x) (x : X) :
    er (Real.exp (v x * (c - a)) * f x) + ∫⁻ s in Set.Ioo a c, er (Real.exp (v x * (s - a)) * ∑ e ∈ I, k e * opt (sg (gn v I k m) (c - s) f) (m e x)) = er (sg (gn v I k m) (c - a) f x) := by
  set M := gn v I k m
  have d : ∀ s, HasDerivAt (fun s => -(Real.exp (v x * (s - a)) * sg M (c - s) f x)) (Real.exp (v x * (s - a)) * ∑ e ∈ I, k e * opt (sg M (c - s) f) (m e x)) s := fun s => by
    have h1 := (cd x).hasFDerivAt.comp_hasDerivAt (c - s) (sg_der M f (c - s))
    have g : HasDerivAt (fun s : ℝ => c - s) (-1) s := by simpa using (hasDerivAt_id' s).const_sub c
    have h2 : HasDerivAt (fun s => sg M (c - s) f x) (-(M (sg M (c - s) f) x)) s := by
      have := HasDerivAt.scomp (h := fun s : ℝ => c - s) s h1 g; rw [neg_one_smul] at this; exact this
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (v x * (s - a))) (Real.exp (v x * (s - a)) * v x) s := by
      have := (((hasDerivAt_id' s).sub_const a).const_mul (v x)).exp; simpa using this
    refine (h3.mul h2).neg.congr_deriv ?_
    rw [gn_ap]; ring
  have nn : ∀ s ∈ Set.Ioo a c, ∀ y, 0 ≤ sg M (c - s) f y := fun s hs y => sg_nn hk (by linarith [hs.2]) f hf y
  rw [FH.HX.Ex.ftc hac (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => d s) fun s hs =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (opt_nn (nn s hs) _))]
  have e : -(Real.exp (v x * (c - a)) * sg M (c - c) f x) - -(Real.exp (v x * (a - a)) * sg M (c - a) f x) = sg M (c - a) f x - Real.exp (v x * (c - a)) * f x := by
    rw [sub_self, sub_self, sg_zero]; simp only [mul_zero, Real.exp_zero, ContinuousLinearMap.one_apply, one_mul]; ring
  rw [e]
  have p1 : 0 ≤ Real.exp (v x * (c - a)) * f x := mul_nonneg (Real.exp_pos _).le (hf x)
  have an : -(Real.exp (v x * (a - a)) * sg M (c - a) f x) ≤ -(Real.exp (v x * (c - a)) * sg M (c - c) f x) := by
    refine (monotoneOn_of_deriv_nonneg (convex_Icc a c) (fun s _ => (d s).continuousAt.continuousWithinAt) (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => ?_) (Set.left_mem_Icc.2 hac) (Set.right_mem_Icc.2 hac) hac
    rw [interior_Icc] at hs; rw [(d s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun e he => mul_nonneg (hk e he) (opt_nn (nn s hs) _))
  rw [← ENNReal.ofReal_add p1 (by linarith)]; congr 1; ring
end gen

/-! ## Words on a finite region -/
section wd
variable (R : Finset Site)
abbrev XR := {x // x ∈ R} → Letter
def rsw (w : Word) : XR R := fun x => w x
open Classical in
def exw (σ : XR R) : Word := fun x => if h : x ∈ R then σ ⟨x, h⟩ else .e
variable {R}
theorem rs_ex (σ : XR R) : rsw R (exw R σ) = σ := by funext x; unfold rsw exw; rw [dif_pos x.2]
/-- a list of units as a partial map of the words on `R` -/
def stR (R : Finset Site) (us : List Unit1) (σ : XR R) : Option (XR R) := (runUnits us (exw R σ)).map (rsw R)
theorem stR_rs : ∀ {us : List Unit1}, (∀ u ∈ us, u.x ∈ R) → ∀ {w w1 : Word}, rsw R w = rsw R w1 → (runUnits us w).map (rsw R) = (runUnits us w1).map (rsw R)
  | [], _, w, w1, h => by simp [runUnits, h]
  | u :: us, hu, w, w1, h => by
    have hx := congrFun h ⟨u.x, hu u List.mem_cons_self⟩
    have hx : w u.x = w1 u.x := hx
    unfold runUnits Unit1.app
    by_cases a : w u.x = u.a
    · rw [if_pos a, if_pos (hx ▸ a)]
      refine stR_rs (us := us) (fun v hv => hu v (List.mem_cons_of_mem _ hv)) ?_
      funext y; have := congrFun h y; unfold rsw at this ⊢
      by_cases hy : y.1 = u.x
      · rw [hy, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hy, Function.update_of_ne hy]; exact this
    · rw [if_neg a, if_neg (hx ▸ a)]
theorem run_inj : ∀ {us : List Unit1} {w w1 u : Word}, runUnits us w = some u → runUnits us w1 = some u → w = w1
  | [], w, w1, u, h, h1 => by simp only [runUnits, Option.some.injEq] at h h1; rw [h, h1]
  | a :: us, w, w1, u, h, h1 => by
    unfold runUnits Unit1.app at h h1
    by_cases p : w a.x = a.a <;> by_cases p1 : w1 a.x = a.a
    · rw [if_pos p] at h; rw [if_pos p1] at h1
      have := run_inj (us := us) h h1
      funext y; by_cases hy : y = a.x
      · rw [hy, p, p1]
      · have := congrFun this y; rwa [Function.update_of_ne hy, Function.update_of_ne hy] at this
    · rw [if_neg p1] at h1; simp at h1
    · rw [if_neg p] at h; simp at h
    · rw [if_neg p] at h; simp at h
theorem run_off : ∀ {us : List Unit1}, (∀ u ∈ us, u.x ∈ R) → ∀ {w u : Word}, runUnits us w = some u → ∀ x, x ∉ R → u x = w x
  | [], _, w, u, h, x, _ => by simp only [runUnits, Option.some.injEq] at h; rw [h]
  | a :: us, hu, w, u, h, x, hx => by
    unfold runUnits Unit1.app at h
    by_cases p : w a.x = a.a
    · rw [if_pos p] at h
      rw [run_off (us := us) (fun v hv => hu v (List.mem_cons_of_mem _ hv)) h x hx, Function.update_of_ne]
      rintro rfl; exact hx (hu a List.mem_cons_self)
    · rw [if_neg p] at h; simp at h
theorem stR_inj {us : List Unit1} (hu : ∀ u ∈ us, u.x ∈ R) : Pinj (stR R us) := fun σ ρ z h1 h2 => by
  unfold stR at h1 h2
  rw [Option.map_eq_some_iff] at h1 h2
  obtain ⟨u1, a1, b1⟩ := h1; obtain ⟨u2, a2, b2⟩ := h2
  have : u1 = u2 := by
    funext x; by_cases hx : x ∈ R
    · have := congrFun (b1.trans b2.symm) ⟨x, hx⟩; exact this
    · rw [run_off hu a1 x hx, run_off hu a2 x hx]; unfold exw; rw [dif_neg hx, dif_neg hx]
  subst this
  rw [← rs_ex σ, ← rs_ex ρ, run_inj a1 a2]
variable (v : Word → ℝ) (k : FreeEvent → ℝ)
/-- the generator on the words of `R` -/
def MR (R : Finset Site) (v : Word → ℝ) (k : FreeEvent → ℝ) : Eu (XR R) →L[ℝ] Eu (XR R) := gn (fun σ => v (exw R σ)) (evs R) k fun e => stR R e.units
/-- the comparison family with end vector `f` at time `b` -/
def FF (R : Finset Site) (v : Word → ℝ) (k : FreeEvent → ℝ) (b : ℝ) (f : Eu (XR R)) : List Timed → ℝ → Eu (XR R)
  | [], a => sg (MR R v k) (b - a) f
  | p :: π, a => sg (MR R v k) (p.t - a) (ua (stR R p.us) (FF R v k b f π p.t))
theorem FF_nn (hk : ∀ e, 0 ≤ k e) {b : ℝ} {f : Eu (XR R)} (hf : ∀ x, 0 ≤ f x) : ∀ (π : List Timed) (a : ℝ), So π → (∀ q ∈ π, a ≤ q.t ∧ q.t ≤ b) → a ≤ b → ∀ x, 0 ≤ FF R v k b f π a x
  | [], a, _, _, hab, x => sg_nn (fun e _ => hk e) (by linarith) f hf x
  | p :: π, a, so, h, hab, x => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 so
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    refine sg_nn (fun e _ => hk e) (by linarith) _ (fun y => ?_) x
    rw [ua_ap]; exact opt_nn (FF_nn hk hf π p.t s2 (fun q hq => ⟨s1 q hq, (h q (List.mem_cons_of_mem _ hq)).2⟩) h2) _
theorem FF_norm {Λ : ℝ} (hΛ : ∀ f, Inner.inner ℝ f (MR R v k f) ≤ Λ * ‖f‖ ^ 2) {b : ℝ} (f : Eu (XR R)) : ∀ (π : List Timed) (a : ℝ), So π → (∀ q ∈ π, a ≤ q.t ∧ q.t ≤ b ∧ ∀ u ∈ q.us, u.x ∈ R) → a ≤ b →
    ‖FF R v k b f π a‖ ≤ Real.exp (Λ * (b - a)) * ‖f‖
  | [], a, _, _, hab => sg_norm hΛ (by linarith) f
  | p :: π, a, so, h, hab => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 so
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    refine (sg_norm hΛ (by linarith) _).trans ?_
    have := (ua_norm (stR_inj h3) _).trans (FF_norm hΛ f π p.t s2 (fun q hq => ⟨s1 q hq, (h q (List.mem_cons_of_mem _ hq)).2⟩) h2)
    refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
/-- linear in the end vector -/
theorem FF_lin {b : ℝ} : ∀ (π : List Timed) (a : ℝ), ∃ L : Eu (XR R) →L[ℝ] Eu (XR R), ∀ f, FF R v k b f π a = L f
  | [], a => ⟨_, fun f => rfl⟩
  | p :: π, a => by obtain ⟨L, hL⟩ := FF_lin π p.t (b := b); exact ⟨(sg (MR R v k) (p.t - a)).comp ((ua (stR R p.us)).comp L), fun f => by unfold FF; rw [hL]; rfl⟩
variable {v k}
theorem stp_opt {us : List Unit1} (hu : ∀ u ∈ us, u.x ∈ R) {f : Eu (XR R)} (w : Word) : stp (fun u => er (f (rsw R u))) us w = er (opt f (stR R us (rsw R w))) := by
  have := stR_rs hu (w := w) (w1 := exw R (rsw R w)) (by rw [rs_ex])
  unfold stR; rw [← this]; unfold stp opt
  cases runUnits us w with
  | none => simp
  | some u => rfl
theorem ok_us {e : FreeEvent} (h : e.ok R) : ∀ u ∈ e.units, u.x ∈ R := by
  cases e with
  | move x o a b a' b' => intro u hu; simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl; exacts [h.1, h.2.1]
  | pin x a a' => intro u hu; simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu; rw [hu]; exact h.1
theorem jsum (hk : ∀ e, 0 ≤ k e) (hz : ∀ e, ¬ e.ok R → k e = 0) {f : Eu (XR R)} (hf : ∀ x, 0 ≤ f x) (w : Word) :
    ∑' e, er (k e) * stp (fun u => er (f (rsw R u))) e.units w = er (∑ e ∈ evs R, k e * opt f (stR R e.units (rsw R w))) := by
  rw [tsum_eq_sum (s := evs R) fun e he => by rw [hz e fun h => he (ok_mem h)]; simp, ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (hk e) (opt_nn hf _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.ok R
  · rw [stp_opt (ok_us he), ENNReal.ofReal_mul (hk e)]
  · rw [hz e he]; simp
/-- the end vector of the word `w'` -/
def dl (w' : Word) : Eu (XR R) := WithLp.toLp 2 fun σ => if σ = rsw R w' then 1 else 0
theorem dl_nn (w' : Word) (x) : 0 ≤ (dl w' : Eu (XR R)) x := by show 0 ≤ if x = rsw R w' then (1:ℝ) else 0; split_ifs <;> norm_num
theorem dl_norm (w' : Word) : ‖(dl w' : Eu (XR R))‖ = 1 := by
  have : (dl w' : Eu (XR R)) = EuclideanSpace.single (rsw R w') 1 := by ext x; show (if x = rsw R w' then (1:ℝ) else 0) = _; simp [Pi.single_apply]
  rw [this]; simp
theorem dl_ind (w' w : Word) : er ((dl w' : Eu (XR R)) (rsw R w)) = FH.HX.Sh.ind (∀ x ∈ R, w x = w' x) := by
  show er (if rsw R w = rsw R w' then 1 else 0) = _
  by_cases h : ∀ x ∈ R, w x = w' x
  · rw [if_pos (by funext x; exact h x x.2), ind_t h, ENNReal.ofReal_one]
  · rw [if_neg fun h' => h fun x hx => congrFun h' ⟨x, hx⟩]; unfold FH.HX.Sh.ind; rw [if_neg h, ENNReal.ofReal_zero]
/-- **the comparison family satisfies the integral inequalities** -/
theorem FF_cmp (hk : ∀ e, 0 ≤ k e) (hz : ∀ e, ¬ e.ok R → k e = 0) (hv : ∀ w, v w = v (exw R (rsw R w))) {b : ℝ} (w' : Word) :
    Cmp v R w' b (fun e => er (k e)) (fun q => ∀ u ∈ q.us, u.x ∈ R) fun π a w => er (FF R v k b (dl w') π a (rsw R w)) := by
  constructor
  · intro a w hab
    refine le_of_eq ?_
    have h := duha (v := fun σ => v (exw R σ)) (I := evs R) (k := k) (m := fun e => stR R e.units) (fun e _ => hk e) hab (dl w') (dl_nn w') (rsw R w)
    rw [← hv, ENNReal.ofReal_mul (Real.exp_pos _).le, dl_ind] at h
    refine Eq.trans ?_ h
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    dsimp only
    rw [jsum hk hz (fun x => FF_nn (R := R) (v := v) (k := k) hk (dl_nn w') [] s List.Pairwise.nil (by simp) hs.2.le x), ← ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
  · intro p π a w so hg
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 so
    obtain ⟨g1, g2, g3⟩ := hg p List.mem_cons_self
    refine le_of_eq ?_
    have n1 := FF_nn (R := R) (v := v) (k := k) hk (dl_nn w') π p.t s2 (fun q hq => ⟨s1 q hq, (hg q (List.mem_cons_of_mem _ hq)).2.2⟩) g3
    have h := duha (v := fun σ => v (exw R σ)) (I := evs R) (k := k) (m := fun e => stR R e.units) (fun e _ => hk e) g2 (ua (stR R p.us) (FF R v k b (dl w') π p.t)) (fun y => by rw [ua_ap]; exact opt_nn n1 _) (rsw R w)
    rw [← hv, ENNReal.ofReal_mul (Real.exp_pos _).le, ua_ap] at h
    refine Eq.trans ?_ h
    congr 1
    · rw [stp_opt g1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    dsimp only
    have n2 := FF_nn (R := R) (v := v) (k := k) hk (dl_nn w') (p :: π) s so (fun q hq => ⟨?_, (hg q hq).2.2⟩) (hs.2.le.trans g3)
    · rw [jsum hk hz n2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
    · rcases List.mem_cons.1 hq with rfl | hq; exacts [hs.2.le, hs.2.le.trans (s1 q hq)]
end wd
/-! ## The kernel -/
open Classical in
/-- rate of a free event -/
def kE (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (R : Finset Site) (e : FreeEvent) : ℝ := if e.ok R then amplitude P g e * Real.exp (mvE b e) else 0
theorem kE_nn {P : Params} {g : ℝ} (hg : 0 ≤ g) (b R e) : 0 ≤ kE P g b R e := by
  unfold kE; split_ifs
  · exact mul_nonneg (by have := P.hτ; cases e <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le
  · exact le_rfl
/-- rate along the path -/
def vE (P : Params) (b : Fin 3 → ℝ) (R : Finset Site) (w : Word) : ℝ := (P.τ * P.μ + b 2) * count R w
theorem vE_rs (P b R) (w : Word) : vE P b R w = vE P b R (exw R (rsw R w)) := by
  unfold vE count; congr 2; refine Finset.sum_congr rfl fun x hx => ?_
  unfold exw rsw; rw [dif_pos hx]
/-- one history -/
theorem weight_Gw {P : Params} {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed} (hp : ∀ q ∈ pres, Q.t0 ≤ q.t ∧ q.t ≤ Q.t1) {K : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hts : ts ∈ simplex Q n) (hK : (∀ i, (ev i).ok Q.sites) → Ψ ⟨w, allActs pres ts ev⟩ ≤ K) :
    weight P g b Ψ Q w w' pres ts ev ≤ er (Real.exp (K - b 2 * (P.ν * Q.vol))) * ((∏ i, er (kE P g b Q.sites (ev i))) * Gw (vE P b Q.sites) Q.sites w' Q.t1 Q.t0 (mg (chron pres) (tl ts ev)) w) := by
  unfold weight; dsimp only
  split_ifs with h
  swap; · exact zero_le _
  obtain ⟨h1, u, hu, hw⟩ := h
  have hF : So (tl ts ev) := by
    exact List.pairwise_ofFn.2 fun i j hij => (hts.1 hij).le
  have e : allActs pres ts ev = mg (chron pres) (tl ts ev) := chron_mg hF
  have t01 : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  obtain ⟨-, o⟩ := occ_Gw Q.sites w' Q.t1 (P.τ * P.μ + b 2) (mg (chron pres) (tl ts ev)) (mg_so (R4.chron_le _) hF) Q.t0 (fun y hy => by
    rcases mg_mem.1 hy with hy | hy
    · exact hp y ((R4.chron_perm _).mem_iff.1 hy)
    · unfold tl at hy; obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy; exact ⟨(hts.2 i).1.le, (hts.2 i).2.le⟩) t01 w u (by rw [← e]; exact hu) hw
  have o' : er (Real.exp ((P.τ * P.μ + b 2) * occupation Q w (allActs pres ts ev))) = Gw (vE P b Q.sites) Q.sites w' Q.t1 Q.t0 (mg (chron pres) (tl ts ev)) w := by
    rw [e]; exact o
  rw [← o', ← ENNReal.ofReal_prod_of_nonneg fun i _ => kE_nn hg _ _ _, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => kE_nn hg _ _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : ∏ i, kE P g b Q.sites (ev i) = (∏ i, amplitude P g (ev i)) * Real.exp (∑ i, mvE b (ev i)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => if_pos (h1 i)
  have a0 : 0 ≤ ∏ i, amplitude P g (ev i) := Finset.prod_nonneg fun i _ => by have := P.hτ; cases ev i <;> simp only [amplitude] <;> positivity
  rw [p, cur_eq, mul_assoc (∏ i, amplitude P g (ev i)), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a0
  have := hK h1; linarith
/-- **the kernel is entrywise at most an explicit product of semigroups and partial injections** -/
theorem kernel_FF {P : Params} {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed} (hp : ∀ q ∈ pres, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1) {K : ℝ}
    (hK : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, (ev i).ok Q.sites) → Ψ ⟨w, allActs pres ts ev⟩ ≤ K) :
    kernel P g b Ψ Q w w' pres ≤ er (Real.exp (K - b 2 * (P.ν * Q.vol)) * FF Q.sites (vE P b Q.sites) (kE P g b Q.sites) Q.t1 (dl w') (chron pres) Q.t0 (rsw Q.sites w)) := by
  have t01 : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have hc := path_tsum (fun e => ENNReal.ofReal_ne_top) (FF_cmp (R := Q.sites) (k := kE P g b Q.sites) (kE_nn hg b Q.sites) (fun e he => if_neg he) (vE_rs P b Q.sites) (b := Q.t1) w') (π := chron pres) (R4.chron_le _) (a := Q.t0) w t01
    (fun q hq => hp q ((R4.chron_perm _).mem_iff.1 hq))
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_left' hc _)
  unfold kernel Tn
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have mS : MeasurableSet (simplex Q n) := Sx_meas Q.t0 Q.t1 n
  exact setLIntegral_mono' mS fun ts hts => weight_Gw hg (fun q hq => (hp q hq).2) hts (hK n ts ev hts)
/-- the form of the generator of a box is at most `Λ` -/
def Fm (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (R : Finset Site) (Λ : ℝ) : Prop := ∀ f, Inner.inner ℝ f (MR R (vE P b R) (kE P g b R) f) ≤ Λ * ‖f‖ ^ 2
/-- **(F8) from a form bound** -/
theorem kernel_le {P : Params} {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed} (hp : ∀ q ∈ pres, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1) {K Λ : ℝ}
    (hK : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, (ev i).ok Q.sites) → Ψ ⟨w, allActs pres ts ev⟩ ≤ K) (hΛ : Fm P g b Q.sites Λ) :
    kernel P g b Ψ Q w w' pres ≤ er (Real.exp (K - b 2 * (P.ν * Q.vol) + Λ * Q.len)) := by
  have t01 : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  refine (kernel_FF hg hp hK).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := FF_norm (R := Q.sites) (v := vE P b Q.sites) (k := kE P g b Q.sites) hΛ (b := Q.t1) (dl w') (chron pres) Q.t0 (R4.chron_le _) (fun q hq => by have := hp q ((R4.chron_perm _).mem_iff.1 hq); exact ⟨this.2.1, this.2.2, this.1⟩) t01
  rw [dl_norm, mul_one, show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring] at h
  exact (le_abs_self _).trans ((PiLp.norm_apply_le _ _).trans h)
/-- **(F8') from a form bound**: for given prescribed actions the kernel, as a matrix between the two end words, is entrywise at most a matrix of norm `≤ e^{K - b₃ν vol + Λ·len}` -/
theorem kernel_mat {P : Params} {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {pres : List Timed} (hp : ∀ q ∈ pres, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1) {K Λ : ℝ}
    (hK : ∀ (w : Word) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, (ev i).ok Q.sites) → Ψ ⟨w, allActs pres ts ev⟩ ≤ K) (hΛ : Fm P g b Q.sites Λ) :
    ∃ L : Eu (XR Q.sites) →L[ℝ] Eu (XR Q.sites), ‖L‖ ≤ Real.exp (K - b 2 * (P.ν * Q.vol) + Λ * Q.len) ∧ ∀ w w', kernel P g b Ψ Q w w' pres ≤ er (L (dl w') (rsw Q.sites w)) := by
  have t01 : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  obtain ⟨L, hL⟩ := FF_lin (R := Q.sites) (vE P b Q.sites) (kE P g b Q.sites) (b := Q.t1) (chron pres) Q.t0
  refine ⟨Real.exp (K - b 2 * (P.ν * Q.vol)) • L, ?_, fun w w' => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f => ?_
    show ‖Real.exp (K - b 2 * (P.ν * Q.vol)) • L f‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add, mul_assoc, ← hL]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := FF_norm (R := Q.sites) (v := vE P b Q.sites) (k := kE P g b Q.sites) hΛ (b := Q.t1) f (chron pres) Q.t0 (R4.chron_le _) (fun q hq => by have := hp q ((R4.chron_perm _).mem_iff.1 hq); exact ⟨this.2.1, this.2.2, this.1⟩) t01
    rwa [show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring] at h
  · refine (kernel_FF hg hp (hK w)).trans (le_of_eq ?_)
    rw [hL]; rfl
end FH.F4
#print axioms FH.F4.kernel_le
#print axioms FH.F4.kernel_mat
