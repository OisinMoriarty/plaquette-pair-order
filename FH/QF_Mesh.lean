/-
FH.QF_Mesh: **real fluxes of `U` through ALL faces of the fine mesh `(1/M)`** (Theorem D.14, Construction): `mesh_field`. They balance exactly in every mesh cell, are `∓ g_f/M²` on the boundary of the unit cube, at most `Hb/M²`,
and `w_κ /M²` on all mesh faces in the closure of a pure cube. Limit of the smoothed fluxes of QF_Field, by compactness. No axioms, no `sorry`.
-/
import FH.QF_Field
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.QF
open FH FH.K
def fl : Fin 3 → Face := ![.x1lo, .x2lo, .tlo]
def fh : Fin 3 → Face := ![.x1hi, .x2hi, .thi]
/-- the step at the plane `k` of the mesh `1/M` -/
def St (ε : ℝ) (M k : ℕ) : ℝ → ℝ := Sg ε (if k = M then 1 else 0) (k / M)
def ph (ε : ℝ) (M l : ℕ) : ℝ → ℝ := St ε M l - St ε M (l + 1)
def AF (U : V3_D → V3_D) (ε : ℝ) (M : ℕ) (d : Fin 3) (c : Fin 3 → ℕ) : ℝ := Ifl U d (Function.update (fun i => ph ε M (c i)) d (deriv (St ε M (c d))))
section
variable {ε : ℝ} {M : ℕ}
theorem St_s (k : ℕ) : Sm (St ε M k) := Sg_s
theorem ph_s (k : ℕ) : Sm (ph ε M k) := (St_s k).sub (St_s _)
theorem abs1 {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
theorem ph_1 (l : ℕ) (t : ℝ) : |ph ε M l t| ≤ 1 := abs1 (Sg_0 _) (Sg_1 _) (Sg_0 _) (Sg_1 _)
theorem frac (M0 : 0 < M) {k : ℕ} (hk : k < M) : (k : ℝ) / M + 1 / M ≤ 1 := by
  have : (0:ℝ) < M := by exact_mod_cast M0
  rw [← add_div, div_le_one this]; exact_mod_cast hk
theorem St_z (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (k : ℕ) : St ε M k 0 = 0 := by
  have hm : (0:ℝ) < M := by exact_mod_cast M0
  unfold St; refine Sg_z he ?_
  split_ifs with h
  · subst h; rw [div_self hm.ne']; have : 1 / (k:ℝ) ≤ 1 := by rw [div_le_one hm]; exact_mod_cast M0
    linarith
  · have : (0:ℝ) ≤ k / M := by positivity
    linarith
theorem St_sl (he : 0 < ε) {c p t : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (h : t < p - ε) : Sg ε c p t = 0 := Sg_z he (by nlinarith)
theorem St_sr (he : 0 < ε) {c p t : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (h : p + ε < t) : Sg ε c p t = 1 := Sg_o he (by nlinarith)
theorem St_o (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) {k : ℕ} (hk : k ≤ M) : St ε M k 1 = 1 := by
  have hm : (0:ℝ) < M := by exact_mod_cast M0
  unfold St; refine Sg_o he ?_
  split_ifs with h
  · subst h; rw [div_self hm.ne']; linarith
  · have := frac M0 (show k < M by omega); linarith
theorem ph_z (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (k : ℕ) : ph ε M k 0 = 0 := by simp [ph, St_z he hM M0]
theorem ph_o (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) {k : ℕ} (hk : k < M) : ph ε M k 1 = 0 := by simp [ph, St_o he hM M0 hk.le, St_o he hM M0 (show k + 1 ≤ M from hk)]
theorem pc {k : ℕ} (M0 : 0 < M) (hk : k ≤ M) : 0 ≤ (k : ℝ) / M ∧ (k : ℝ) / M ≤ 1 := by
  have hm : (0:ℝ) < M := by exact_mod_cast M0
  exact ⟨by positivity, by rw [div_le_one hm]; exact_mod_cast hk⟩
theorem c01 (P : Prop) [Decidable P] : (0:ℝ) ≤ (if P then 1 else 0) ∧ (if P then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
theorem ph_m (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (l : ℕ) (t : ℝ) : 0 ≤ ph ε M l t := by
  have hm : (0:ℝ) < M := by exact_mod_cast M0
  have e : ((l + 1 : ℕ) : ℝ) / M = l / M + 1 / M := by push_cast; rw [add_div]
  show 0 ≤ St ε M l t - St ε M (l + 1) t
  by_cases h : t ≤ (l:ℝ) / M
  · have : St ε M (l + 1) t = 0 := Sg_z he (by have := c01 (l + 1 = M); rw [e]; nlinarith)
    rw [this, sub_zero]; exact Sg_0 _
  · by_cases h2 : l = M
    · have : St ε M l t = 1 := Sg_o he (by rw [if_pos h2]; linarith)
      rw [this]; linarith [Sg_1 (ε := ε) (c := if l + 1 = M then 1 else 0) (p := ((l+1:ℕ):ℝ) / M) t, show St ε M (l+1) t = Sg ε (if l + 1 = M then 1 else 0) (((l+1:ℕ):ℝ) / M) t from rfl]
    · unfold St Sg; rw [sub_nonneg, if_neg h2]; refine Real.smoothTransition.monotone ?_
      have : (t - ((l+1:ℕ):ℝ) / M) / ε + 1 ≤ (t - (l:ℝ) / M) / ε + 0 := by
        rw [e, div_add_one he.ne', add_zero]; exact div_le_div_of_nonneg_right (by linarith) he.le
      have := (c01 (l + 1 = M)).2; linarith
theorem ph_i (he : 0 < ε) (M0 : 0 < M) {k : ℕ} (hk : k < M) : |(∫ t in I1, ph ε M k t) - 1 / M| ≤ 4 * ε := by
  have a := Sg_int he (c01 (k = M)) (pc M0 hk.le); have b := Sg_int he (c01 (k + 1 = M)) (pc M0 (show k + 1 ≤ M from hk))
  have e : ∫ t in I1, ph ε M k t = (∫ t in I1, St ε M k t) - ∫ t in I1, St ε M (k + 1) t := integral_sub (I1i (St_s k).continuous) (I1i (St_s _).continuous)
  rw [e]; unfold St
  have e' : ((k + 1 : ℕ) : ℝ) / M = k / M + 1 / M := by push_cast; rw [add_div]
  rw [e'] at b ⊢; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem dSt (k : ℕ) : deriv (ph ε M k) = deriv (St ε M k) - deriv (St ε M (k + 1)) := by
  funext t; exact deriv_sub ((St_s k).differentiable (by simp) t) ((St_s _).differentiable (by simp) t)
theorem dI (he : 0 < ε) {u v : ℝ → ℝ} (hu : Sm u) (hv : Sm v) (h1 : ∫ t in I1, |deriv u t| ≤ 1) (h2 : ∫ t in I1, |deriv v t| ≤ 1) : ∫ t in I1, |deriv (u - v) t| ≤ 2 := by
  have e : deriv (u - v) = deriv u - deriv v := by funext t; exact deriv_sub (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)
  have cu := hu.continuous_deriv (by simp); have cv := hv.continuous_deriv (by simp)
  rw [e]
  calc _ ≤ ∫ t in I1, (|deriv u t| + |deriv v t|) := integral_mono (I1i (cu.sub cv).abs) ((I1i cu.abs).add (I1i cv.abs)) fun t => abs_sub _ _
    _ ≤ 2 := by rw [integral_add (I1i cu.abs) (I1i cv.abs)]; linarith
end
section
variable {g : Face → ℝ} {n : ℕ} {w : Fin n → V3_D} {Hb : ℝ} {jmax : ℕ} {U : V3_D → V3_D} {pure exc : Finset (ℕ × ℕ × ℕ × ℕ)} {κ : ℕ × ℕ × ℕ × ℕ → Fin n} {ε : ℝ} {M : ℕ}
theorem sumF (h : Face → ℝ) : ∑ F, h F = h .x1lo + h .x1hi + h .x2lo + h .x2hi + h .tlo + h .thi := by
  have : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by ext F; cases F <;> simp
  rw [this]
  repeat rw [Finset.sum_insert (by simp)]
  rw [Finset.sum_singleton]; ring
/-- the two boundary terms of slot `d` -/
theorem bdr (g : Face → ℝ) (d : Fin 3) {f : Fin 3 → ℝ → ℝ} (h : ∀ i ≠ d, f i 0 = 0 ∧ f i 1 = 0) :
    ∑ F, g F * K.Fc (chi f) (axis F).1 (axis F).2 = (g (fl d) * f d 0 + g (fh d) * f d 1) * ∏ j, ∫ t in I1, f (d.succAbove j) t := by
  simp only [Fc_chi]
  rw [sumF]
  fin_cases d
  · have a := h 1 (by decide); have b := h 2 (by decide); simp [axis, fl, fh, a.1, a.2, b.1, b.2]; ring
  · have a := h 0 (by decide); have b := h 2 (by decide); simp [axis, fl, fh, a.1, a.2, b.1, b.2]; ring
  · have a := h 0 (by decide); have b := h 1 (by decide); simp [axis, fl, fh, a.1, a.2, b.1, b.2]; ring
theorem AF_bal (hF : FieldOk g w Hb jmax U pure exc κ) (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (c : Fin 3 → ℕ) (hc : ∀ i, c i < M) :
    ∑ d, (AF U ε M d (Function.update c d (c d + 1)) - AF U ε M d c) = 0 := by
  have h := weak hF (f := fun i => ph ε M (c i)) fun i => ph_s _
  rw [bdr g 0 fun i _ => ⟨ph_z he hM M0 _, ph_o he hM M0 (hc i)⟩, ph_z he hM M0, ph_o he hM M0 (hc 0)] at h
  simp only [mul_zero, add_zero, zero_mul] at h
  rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [neg_sub]
  have cd := fun k => (St_s (ε := ε) (M := M) k).continuous_deriv (by simp)
  have e : AF U ε M d (Function.update c d (c d + 1)) = Ifl U d (Function.update (fun i => ph ε M (c i)) d (deriv (St ε M (c d + 1)))) := by
    unfold AF; rw [Function.update_self]; congr 1; funext i
    by_cases hi : i = d
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [e]; unfold AF
  rw [Ifl_upd hF d (fun i => (ph_s _).continuous) d (cd _) (cd _), dSt]
theorem AF_all (hF : FieldOk g w Hb jmax U pure exc κ) (he : 0 < ε) (d : Fin 3) (c : Fin 3 → ℕ) : |AF U ε M d c| ≤ Hb := by
  have := Ifl_bd1 hF d (f := Function.update (fun i => ph ε M (c i)) d (deriv (St ε M (c d)))) (cont_upd (fun i => (ph_s _).continuous) ((St_s _).continuous_deriv (by simp))) d (A := 1) (B := 1)
    (by rw [Function.update_self]; exact Sg_i he) le_rfl fun k hk => by rw [Function.update_of_ne hk]; exact le1 (ph_1 _)
  simpa using this
theorem prd (d : Fin 3) (f : Fin 3 → ℝ) : ∏ i, f i = f d * ∏ j, f (d.succAbove j) := Fin.prod_univ_succAbove f d
theorem AF_bd (hF : FieldOk g w Hb jmax U pure exc κ) (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (d : Fin 3) (c : Fin 3 → ℕ) :
    |AF U ε M d c| ≤ Hb * ∏ j : Fin 2, ∫ t in I1, ph ε M (c (d.succAbove j)) t := by
  refine (Ifl_bd hF d (cont_upd (fun i => (ph_s _).continuous) ((St_s _).continuous_deriv (by simp)))).trans (mul_le_mul_of_nonneg_left ?_ (Hb0 hF))
  rw [prd d]
  have e : ∀ j : Fin 2, ∫ t in I1, |Function.update (fun i => ph ε M (c i)) d (deriv (St ε M (c d))) (d.succAbove j) t| = ∫ t in I1, ph ε M (c (d.succAbove j)) t := fun j => by
    rw [Function.update_of_ne (Fin.succAbove_ne d j)]
    exact integral_congr_ae (Eventually.of_forall fun t => abs_of_nonneg (ph_m he hM M0 _ t))
  simp only [e, Function.update_self]
  refine (mul_le_mul_of_nonneg_right (Sg_i he) (Finset.prod_nonneg fun j _ => integral_nonneg fun t => ph_m he hM M0 _ t)).trans (by rw [one_mul])
theorem hdp (he : 0 < ε) (c : Fin 3 → ℕ) (d : Fin 3) (u : ℝ → ℝ) : ∀ i ≠ d, (∫ t in I1, |Function.update (fun i => ph ε M (c i)) d u i t| ≤ 2) ∧ ∫ t in I1, |deriv (Function.update (fun i => ph ε M (c i)) d u i) t| ≤ 2 := fun i hi => by
  rw [Function.update_of_ne hi]
  exact ⟨(le1 (ph_1 _)).trans one_le_two, dI he (St_s _) (St_s _) (Sg_i he) (Sg_i he)⟩
/-- changing the cutoff in slot `d` -/
theorem AF_sw (hF : FieldOk g w Hb jmax U pure exc κ) (he : 0 < ε) (hM : ε ≤ 1 / M) (M0 : 0 < M) (d : Fin 3) (c : Fin 3 → ℕ) (hc : ∀ i ≠ d, c i < M) {u v : ℝ → ℝ} (hu : Sm u) (hv : Sm v) (h : ∫ t in I1, |(u - v) t| ≤ 2 * ε) :
    |Ifl U d (Function.update (fun i => ph ε M (c i)) d (deriv u)) - Ifl U d (Function.update (fun i => ph ε M (c i)) d (deriv v)) -
      (g (fl d) * (u 0 - v 0) + g (fh d) * (u 1 - v 1)) * ∏ j, ∫ t in I1, ph ε M (c (d.succAbove j)) t| ≤ 8 * Hb * (2 * ε) := by
  have h1 := swap hF d (f := Function.update (fun i => ph ε M (c i)) d (u - v)) (fun i => by
    by_cases hi : i = d
    · subst hi; rw [Function.update_self]; exact hu.sub hv
    · rw [Function.update_of_ne hi]; exact ph_s _) (hdp he c d _) (η := 2 * ε) (by rw [Function.update_self]; exact h)
  rw [bdr g d fun i hi => by rw [Function.update_of_ne hi]; exact ⟨ph_z he hM M0 _, ph_o he hM M0 (hc i hi)⟩] at h1
  rw [Function.update_idem, Function.update_self] at h1
  have e : deriv (u - v) = deriv u - deriv v := by funext t; exact deriv_sub (hu.differentiable (by simp) t) (hv.differentiable (by simp) t)
  rw [Ifl_upd hF d (fun i => (ph_s _).continuous) d (hu.continuous_deriv (by simp)) (hv.continuous_deriv (by simp)), ← e]
  have e2 : ∀ j : Fin 2, Function.update (fun i => ph ε M (c i)) d (u - v) (d.succAbove j) = ph ε M (c (d.succAbove j)) := fun j => by rw [Function.update_of_ne (Fin.succAbove_ne d j)]
  simp only [e2, Pi.sub_apply] at h1 ⊢
  exact h1
/-- a slot function supported in the pure cube -/
theorem Ifl_pure (hF : FieldOk g w Hb jmax U pure exc κ) {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ pure) (d : Fin 3) {f : Fin 3 → ℝ → ℝ}
    (h : ∀ i t, t ∉ Set.Ico ((ix q i : ℝ) / 2 ^ q.1) ((ix q i + 1 : ℝ) / 2 ^ q.1) → f i t = 0) : Ifl U d f = w (κ q) d * ∏ i, ∫ t in I1, f i t := by
  unfold Ifl
  rw [← int_prod, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show U x d * chi f x = w (κ q) d * ∏ i, f i (x i)
  by_cases hx : x ∈ dyCube q
  · rw [hF.val q hq x hx]; rfl
  · have : chi f x = 0 := by
      unfold dyCube at hx; rw [Set.mem_univ_pi] at hx; push_neg at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (h i _ hi)
    rw [this]; unfold chi at this; rw [this]; ring
/-! ### the limit -/
/-- the statement, for a table `A` of fluxes in the positive directions: `A d c` belongs to the plane `c_d /M` normal to `d` and the square with corner `(c_i /M)`, `i ≠ d` -/
structure MeshF (g : Face → ℝ) (w : Fin n → V3_D) (Hb : ℝ) (pure : Finset (ℕ × ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ × ℕ → Fin n) (M : ℕ) (A : Fin 3 → (Fin 3 → ℕ) → ℝ) : Prop where
  bal : ∀ c : Fin 3 → ℕ, (∀ i, c i < M) → ∑ d, (A d (Function.update c d (c d + 1)) - A d c) = 0
  lo : ∀ d c, (∀ i ≠ d, c i < M) → c d = 0 → A d c = -g (fl d) / M ^ 2
  hi : ∀ d c, (∀ i ≠ d, c i < M) → c d = M → A d c = g (fh d) / M ^ 2
  bd : ∀ d c, (∀ i ≠ d, c i < M) → |A d c| ≤ Hb / M ^ 2
  val : ∀ q ∈ pure, ∀ (R : ℕ), 2 ^ q.1 * R = M → ∀ d c, (∀ i ≠ d, ix q i * R ≤ c i ∧ c i < (ix q i + 1) * R) → ix q d * R ≤ c d → c d ≤ (ix q d + 1) * R → A d c = w (κ q) d / M ^ 2
variable (M) in
def eps (N : ℕ) : ℝ := 1 / (M * (N + 1))
theorem eps_p (M0 : 0 < M) (N : ℕ) : 0 < eps M N := by unfold eps; have : (0:ℝ) < M := by exact_mod_cast M0
                                                       positivity
theorem eps_l (M0 : 0 < M) (N : ℕ) : eps M N ≤ 1 / M := by
  have : (0:ℝ) < M := by exact_mod_cast M0
  unfold eps; refine div_le_div_of_nonneg_left zero_le_one this ?_
  have : (0:ℝ) ≤ N := Nat.cast_nonneg _; nlinarith
theorem eps_t (M0 : 0 < M) : Tendsto (eps M) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0)).const_mul (1 / (M:ℝ))
  rw [mul_zero] at h; refine h.congr fun N => ?_
  unfold eps; rw [one_div_mul_one_div]
theorem lim_of {a : ℕ → ℝ} {y C : ℝ} {φ : ℕ → ℕ} (M0 : 0 < M) (hφ : StrictMono φ) (h : ∀ N, |a N - y| ≤ C * eps M (φ N)) : Tendsto a atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := ((eps_t M0).comp hφ.tendsto_atTop).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) h this
theorem mesh_field (hF : FieldOk g w Hb jmax U pure exc κ) (M0 : 0 < M) : ∃ A, MeshF g w Hb pure κ M A := by
  have hm : (0:ℝ) < M := by exact_mod_cast M0
  let a : ℕ → (Fin 3 × (Fin 3 → ℕ)) → ℝ := fun N x => AF U (eps M N) M x.1 x.2
  have cp : IsCompact (Set.univ.pi fun _ : Fin 3 × (Fin 3 → ℕ) => Set.Icc (-Hb) Hb) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨A, -, φ, hφ, hA⟩ := cp.tendsto_subseq (x := a) fun N x _ => abs_le.1 (AF_all hF (eps_p M0 N) _ _)
  have hA' : ∀ d c, Tendsto (fun N => AF U (eps M (φ N)) M d c) atTop (𝓝 (A (d, c))) := fun d c => (tendsto_pi_nhds.1 hA) (d, c)
  have ip : ∀ k < M, Tendsto (fun N => ∫ t in I1, ph (eps M (φ N)) M k t) atTop (𝓝 (1 / M)) := fun k hk => lim_of M0 hφ fun N => ph_i (eps_p M0 _) M0 hk
  have ip2 : ∀ (d : Fin 3) (c : Fin 3 → ℕ), (∀ i ≠ d, c i < M) → Tendsto (fun N => ∏ j : Fin 2, ∫ t in I1, ph (eps M (φ N)) M (c (d.succAbove j)) t) atTop (𝓝 (1 / M ^ 2)) := fun d c hc => by
    have := tendsto_finset_prod Finset.univ fun (j : Fin 2) _ => ip _ (hc (d.succAbove j) (Fin.succAbove_ne d j))
    simpa [Fin.prod_univ_two, sq, mul_comm] using this
  have H0 := Hb0 hF
  have key : ∀ (d : Fin 3) (c : Fin 3 → ℕ), (∀ i ≠ d, c i < M) → ∀ (u v : ℝ → ℝ → ℝ) (y0 y1 : ℝ), (∀ e, Sm (u e)) → (∀ e, Sm (v e)) → (∀ e : ℝ, 0 < e → e ≤ 1 / M → (∫ t in I1, |(u e - v e) t| ≤ 2 * e) ∧ u e 0 - v e 0 = y0 ∧ u e 1 - v e 1 = y1) →
      Tendsto (fun N => Ifl U d (Function.update (fun i => ph (eps M (φ N)) M (c i)) d (deriv (u (eps M (φ N))))) - Ifl U d (Function.update (fun i => ph (eps M (φ N)) M (c i)) d (deriv (v (eps M (φ N)))))) atTop (𝓝 ((g (fl d) * y0 + g (fh d) * y1) * (1 / M ^ 2))) := fun d c hc u v y0 y1 su sv h => by
    have h1 : Tendsto (fun N => (Ifl U d (Function.update (fun i => ph (eps M (φ N)) M (c i)) d (deriv (u (eps M (φ N))))) - Ifl U d (Function.update (fun i => ph (eps M (φ N)) M (c i)) d (deriv (v (eps M (φ N)))))) - (g (fl d) * y0 + g (fh d) * y1) * ∏ j : Fin 2, ∫ t in I1, ph (eps M (φ N)) M (c (d.succAbove j)) t) atTop (𝓝 0) :=
      lim_of (C := 16 * Hb) M0 hφ fun N => by
        obtain ⟨h1, h2, h3⟩ := h _ (eps_p M0 (φ N)) (eps_l M0 _)
        have := AF_sw hF (eps_p M0 (φ N)) (eps_l M0 _) M0 d c hc (su _) (sv _) h1
        rw [h2, h3] at this; rw [sub_zero]; exact this.trans (le_of_eq (by ring))
    have h2 := h1.add ((ip2 d c hc).const_mul (g (fl d) * y0 + g (fh d) * y1))
    rw [zero_add] at h2; exact h2.congr fun N => by ring
  have z1 : ∀ (d : Fin 3) (y : ℝ) (f : Fin 3 → ℝ → ℝ) , Ifl U d (Function.update f d (deriv (fun _ => y))) = 0 := fun d y f => by
    unfold Ifl; simp only [deriv_const']
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    show U x d * chi _ x = 0
    rw [show chi (Function.update f d fun _ => (0:ℝ)) x = 0 from Finset.prod_eq_zero (Finset.mem_univ d) (by rw [Function.update_self]), mul_zero]
  refine ⟨fun d c => A (d, c), ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    refine tendsto_nhds_unique (tendsto_finset_sum _ fun d _ => (hA' d _).sub (hA' d c)) ?_
    exact tendsto_const_nhds.congr fun N => (AF_bal hF (eps_p M0 _) (eps_l M0 _) M0 c hc).symm
  · intro d c hc h0
    have h := key d c hc (fun e => St e M 0) (fun _ => fun _ => 1) (-1) 0 (fun e => St_s 0) (fun e => contDiff_const) fun e he hM => ⟨small he (p := ((0:ℕ):ℝ) / M) (fun t => abs1 (Sg_0 _) (Sg_1 _) zero_le_one le_rfl) fun t hI ht => by
        rcases ht with ht | ht
        · exfalso; have := hI.1; simp at ht; linarith
        · show St e M 0 t - 1 = 0
          rw [show St e M 0 t = 1 from St_sr he (c01 _) ht, sub_self], by simp [St_z he hM M0], by simp [St_o he hM M0 (Nat.zero_le _)]⟩
    simp only [z1 d, sub_zero] at h
    rw [mul_zero, add_zero, mul_neg_one, mul_one_div] at h
    refine tendsto_nhds_unique ((hA' d c).congr fun N => ?_) h
    unfold AF; rw [h0]
  · intro d c hc h0
    have h := key d c hc (fun e => St e M M) (fun _ => fun _ => 0) 0 1 (fun e => St_s M) (fun e => contDiff_const) fun e he hM => ⟨small he (p := (M:ℝ) / M) (fun t => abs1 (Sg_0 _) (Sg_1 _) le_rfl zero_le_one) fun t hI ht => by
        rcases ht with ht | ht
        · show St e M M t - 0 = 0
          rw [show St e M M t = 0 from St_sl he (c01 _) ht, sub_self]
        · exfalso; have := hI.2; rw [div_self hm.ne'] at ht; linarith, by simp [St_z he hM M0], by simp [St_o he hM M0 le_rfl]⟩
    simp only [z1 d, sub_zero] at h
    rw [mul_zero, zero_add, mul_one, mul_one_div] at h
    refine tendsto_nhds_unique ((hA' d c).congr fun N => ?_) h
    unfold AF; rw [h0]
  · intro d c hc
    refine (le_of_tendsto_of_tendsto' (hA' d c).abs ((ip2 d c hc).const_mul Hb) (fun N => AF_bd hF (eps_p M0 _) (eps_l M0 _) M0 d c)).trans (le_of_eq (by ring))
  · intro q hq R hR d c hc h1 h2
    have qe : q ∉ exc := Finset.disjoint_left.1 hF.disj hq
    have qu : q ∈ pure ∪ exc := Finset.mem_union_left _ hq
    have iq : ∀ i, 1 ≤ ix q i ∧ ix q i + 2 ≤ 2 ^ q.1 := fun i => by
      have a : ix q i < 2 ^ q.1 := by obtain ⟨-, h1, h2, h3⟩ := hF.idx q qu; fin_cases i; exacts [h1, h2, h3]
      have b : ¬ (ix q i = 0 ∨ ix q i = 2 ^ q.1 - 1) := fun h => qe (hF.bdy q qu ⟨i, h⟩)
      omega
    have R0 : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hR; omega
    have hr : (0:ℝ) < R := by exact_mod_cast R0
    have t0 : (0:ℝ) < 2 ^ q.1 := by positivity
    have hMR : (M:ℝ) = 2 ^ q.1 * R := by rw [← hR]; push_cast; ring
    have iM : ∀ i, 1 ≤ ix q i * R ∧ (ix q i + 1) * R < M := fun i => by
      obtain ⟨a, b⟩ := iq i
      exact ⟨Nat.mul_pos a R0, by rw [← hR]; exact Nat.mul_lt_mul_of_pos_right (by omega) R0⟩
    have cM : ∀ i, 1 ≤ c i ∧ c i < M := fun i => by
      by_cases hi : i = d
      · subst hi; have := iM i; omega
      · have := iM i; have := hc i hi; omega
    have lq : ∀ i (k : ℕ), ix q i * R ≤ k → (ix q i : ℝ) / 2 ^ q.1 ≤ k / M := fun i k h => by
      rw [hMR, div_le_div_iff₀ t0 (by positivity)]; have : (ix q i : ℝ) * R ≤ k := by exact_mod_cast h
      nlinarith
    have rq : ∀ i (k : ℕ), k ≤ (ix q i + 1) * R → (k : ℝ) / M ≤ (ix q i + 1) / 2 ^ q.1 := fun i k h => by
      rw [hMR, div_le_div_iff₀ (by positivity) t0]; have : (k : ℝ) ≤ (ix q i + 1) * R := by exact_mod_cast h
      nlinarith
    let cu : ℝ := if c d = ix q d * R then 0 else 1
    have hcu : 0 ≤ cu ∧ cu ≤ 1 := by simp only [cu]; split_ifs <;> norm_num
    let v : ℝ → ℝ → ℝ := fun e => Sg e cu (c d / M)
    have p1 : ∀ k : ℕ, 1 ≤ k → 1 / (M:ℝ) ≤ k / M := fun k hk => div_le_div_of_nonneg_right (by exact_mod_cast hk) hm.le
    have v0 : ∀ e : ℝ, 0 < e → e ≤ 1 / M → v e 0 = 0 ∧ v e 1 = 1 := fun e he hM => ⟨Sg_z he (by have := p1 _ (cM d).1; have : cu * e ≤ 1 * e := mul_le_mul_of_nonneg_right hcu.2 he.le; linarith), Sg_o he (by have := frac M0 (cM d).2; have : 0 ≤ cu * e := mul_nonneg hcu.1 he.le; linarith)⟩
    have h := key d c (fun i _ => (cM i).2) (fun e => St e M (c d)) v 0 0 (fun e => St_s _) (fun e => Sg_s) fun e he hM => ⟨small he (p := (c d:ℝ) / M) (fun t => abs1 (Sg_0 _) (Sg_1 _) (Sg_0 _) (Sg_1 _)) fun t hI ht => by
        show St e M (c d) t - Sg e cu (c d / M) t = 0
        rcases ht with ht | ht
        · rw [show St e M (c d) t = 0 from St_sl he (c01 _) ht, St_sl he hcu ht, sub_self]
        · rw [show St e M (c d) t = 1 from St_sr he (c01 _) ht, St_sr he hcu ht, sub_self], by
        show St e M (c d) 0 - v e 0 = 0; rw [St_z he hM M0, (v0 e he hM).1, sub_self], by
        show St e M (c d) 1 - v e 1 = 0; rw [St_o he hM M0 (cM d).2.le, (v0 e he hM).2, sub_self]⟩
    rw [mul_zero, mul_zero, add_zero, zero_mul] at h
    -- tangential slots
    let ψ : ℝ → Fin 3 → ℝ → ℝ := fun e i => Sg e 0 (c i / M) - Sg e 1 ((c i + 1 : ℕ) / M)
    have ψs : ∀ e i, Sm (ψ e i) := fun e i => Sg_s.sub Sg_s
    have ψ1 : ∀ e i t, |ψ e i t| ≤ 1 := fun e i t => abs1 (Sg_0 _) (Sg_1 _) (Sg_0 _) (Sg_1 _)
    let F : ℝ → Fin 3 → ℝ → ℝ := fun e => Function.update (ψ e) d (deriv (v e))
    have ii : ∀ e, 0 < e → ∀ i, |(∫ t in I1, ψ e i t) - 1 / M| ≤ 4 * e := fun e he i => by
      have a := Sg_int he (c := 0) ⟨le_rfl, zero_le_one⟩ (pc M0 (cM i).2.le); have b := Sg_int he (c := 1) ⟨zero_le_one, le_rfl⟩ (pc M0 (show c i + 1 ≤ M from (cM i).2))
      have e1 : ∫ t in I1, ψ e i t = (∫ t in I1, Sg e 0 (c i / M) t) - ∫ t in I1, Sg e 1 ((c i + 1 : ℕ) / M) t := integral_sub (I1i Sg_s.continuous) (I1i Sg_s.continuous)
      rw [e1]
      have e' : ((c i + 1 : ℕ) : ℝ) / M = c i / M + 1 / M := by push_cast; rw [add_div]
      rw [e'] at b ⊢; rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
    have st : ∀ e, 0 < e → |Ifl U d (Function.update (fun i => ph e M (c i)) d (deriv (v e))) - Ifl U d (F e)| ≤ 4 * Hb * e := fun e he => by
      set i1 := d.succAbove 0 with hi1; set i2 := d.succAbove 1 with hi2
      have n1 : i1 ≠ d := Fin.succAbove_ne d 0
      have n2 : i2 ≠ d := Fin.succAbove_ne d 1
      have n3 : i1 ≠ i2 := by intro h; have := Fin.succAbove_right_injective h; simp at this
      have al : ∀ i, i = d ∨ i = i1 ∨ i = i2 := fun i => by
        rcases Fin.eq_self_or_eq_succAbove d i with h | ⟨j, h⟩
        · exact Or.inl h
        · fin_cases j; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
      set f0 := Function.update (fun i => ph e M (c i)) d (deriv (v e)) with hf0
      set f1 := Function.update f0 i1 (ψ e i1) with hf1
      have dc : Continuous (deriv (v e)) := (Sg_s : Sm (v e)).continuous_deriv (by simp)
      have c0 : ∀ i, Continuous (f0 i) := cont_upd (fun i => (ph_s _).continuous) dc
      have c1 : ∀ i, Continuous (f1 i) := cont_upd c0 (ψs _ _).continuous
      have e0 : f0 = Function.update f0 i1 (ph e M (c i1)) := by
        funext i; by_cases hi : i = i1
        · subst hi; rw [Function.update_self, hf0, Function.update_of_ne n1]
        · rw [Function.update_of_ne hi]
      have e1 : f1 = Function.update f1 i2 (ph e M (c i2)) := by
        funext i; by_cases hi : i = i2
        · subst hi; rw [Function.update_self, hf1, Function.update_of_ne n3.symm, hf0, Function.update_of_ne n2]
        · rw [Function.update_of_ne hi]
      have e2 : F e = Function.update f1 i2 (ψ e i2) := by
        funext i; rcases al i with rfl | rfl | rfl
        · rw [Function.update_of_ne n2.symm, hf1, Function.update_of_ne n1.symm, hf0]; simp only [F, Function.update_self]
        · rw [Function.update_of_ne n3, hf1, Function.update_self]; simp only [F]; rw [Function.update_of_ne n1]
        · rw [Function.update_self]; simp only [F]; rw [Function.update_of_ne n2]
      have sm : ∀ i, ∫ t in I1, |(ph e M (c i) - ψ e i) t| ≤ 2 * e := fun i => small he (p := ((c i + 1 : ℕ):ℝ) / M) (fun t => by
          have x1 := Sg_0 (ε := e) (c := if c i + 1 = M then 1 else 0) (p := ((c i + 1 : ℕ):ℝ) / M) t; have x2 := Sg_1 (ε := e) (c := if c i + 1 = M then 1 else 0) (p := ((c i + 1 : ℕ):ℝ) / M) t
          have x3 := Sg_0 (ε := e) (c := 1) (p := ((c i + 1 : ℕ):ℝ) / M) t; have x4 := Sg_1 (ε := e) (c := 1) (p := ((c i + 1 : ℕ):ℝ) / M) t
          have x5 : (ph e M (c i) - ψ e i) t = Sg e 1 ((c i + 1 : ℕ) / M) t - Sg e (if c i + 1 = M then 1 else 0) ((c i + 1 : ℕ) / M) t := by
            simp only [ph, ψ, St, Pi.sub_apply, if_neg (cM i).2.ne]; ring
          rw [x5]; exact abs1 x3 x4 x1 x2) fun t hI ht => by
          have x5 : (ph e M (c i) - ψ e i) t = Sg e 1 ((c i + 1 : ℕ) / M) t - Sg e (if c i + 1 = M then 1 else 0) ((c i + 1 : ℕ) / M) t := by
            simp only [ph, ψ, St, Pi.sub_apply, if_neg (cM i).2.ne]; ring
          rw [x5]
          rcases ht with ht | ht
          · rw [St_sl he (c01 _) ht, St_sl he ⟨zero_le_one, le_rfl⟩ ht, sub_self]
          · rw [St_sr he (c01 _) ht, St_sr he ⟨zero_le_one, le_rfl⟩ ht, sub_self]
      have b0 : ∀ i, ∫ t in I1, |f0 i t| ≤ 1 := fun i => by
        by_cases hi : i = d
        · subst hi; rw [hf0, Function.update_self]; exact Sg_i he
        · rw [hf0, Function.update_of_ne hi]; exact le1 (ph_1 _)
      have b1 : ∀ i, ∫ t in I1, |f1 i t| ≤ 1 := fun i => by
        by_cases hi : i = i1
        · subst hi; rw [hf1, Function.update_self]; exact le1 (ψ1 _ _)
        · rw [hf1, Function.update_of_ne hi]; exact b0 i
      have q1 : |Ifl U d f0 - Ifl U d f1| ≤ Hb * (2 * e * 1 ^ 2) := by
        rw [e0, hf1, Ifl_upd hF d c0 i1 (ph_s _).continuous (ψs _ _).continuous]
        exact Ifl_bd1 hF d (cont_upd c0 ((ph_s _).continuous.sub (ψs _ _).continuous)) i1 (by rw [Function.update_self]; exact sm i1) le_rfl fun k hk => by rw [Function.update_of_ne hk]; exact b0 k
      have q2 : |Ifl U d f1 - Ifl U d (F e)| ≤ Hb * (2 * e * 1 ^ 2) := by
        rw [e2]; nth_rw 1 [e1]
        rw [Ifl_upd hF d c1 i2 (ph_s _).continuous (ψs _ _).continuous]
        exact Ifl_bd1 hF d (cont_upd c1 ((ph_s _).continuous.sub (ψs _ _).continuous)) i2 (by rw [Function.update_self]; exact sm i2) le_rfl fun k hk => by rw [Function.update_of_ne hk]; exact b1 k
      calc _ ≤ |Ifl U d f0 - Ifl U d f1| + |Ifl U d f1 - Ifl U d (F e)| := abs_sub_le _ _ _
        _ ≤ _ := by linarith
    have pv : ∀ e : ℝ, 0 < e → e ≤ 1 / M → Ifl U d (F e) = w (κ q) d * ∏ j, ∫ t in I1, ψ e (d.succAbove j) t := fun e he hM => by
      have h1M : 1 / (M:ℝ) * R = 1 / 2 ^ q.1 := by rw [hMR]; field_simp
      rw [Ifl_pure hF hq d (f := F e), prd d]
      · have : ∫ t in I1, F e d t = 1 := by simp only [F, Function.update_self]; exact (ftc (Sg_s : Sm (v e))).trans (by show v e 1 - v e 0 = 1; rw [(v0 e he hM).1, (v0 e he hM).2, sub_zero])
        rw [this, one_mul]; congr 1; refine Finset.prod_congr rfl fun j _ => ?_
        simp only [F]; rw [Function.update_of_ne (Fin.succAbove_ne d j)]
      · intro i t ht
        rw [Set.mem_Ico, not_and_or, not_le, not_lt] at ht
        by_cases hi : i = d
        · subst hi; simp only [F, Function.update_self]
          have dz : v e t = 0 → deriv (v e) t = 0 := fun h => IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by show v e t ≤ v e y; rw [h]; exact Sg_0 _)
          have do' : v e t = 1 → deriv (v e) t = 0 := fun h => IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by show v e y ≤ v e t; rw [h]; exact Sg_1 _)
          by_cases hh : c i = ix q i * R
          · have cz : cu = 0 := if_pos hh
            have ep : (c i : ℝ) / M = ix q i / 2 ^ q.1 := by rw [hh, hMR]; push_cast; field_simp
            rcases ht with ht | ht
            · refine dz (Sg_z he ?_); rw [cz, ep]; linarith
            · refine do' (Sg_o he ?_); rw [cz, ep]
              have : e ≤ 1 / 2 ^ q.1 := by rw [← h1M]; have : (1:ℝ) ≤ R := by exact_mod_cast R0
                                           have : 0 < 1 / (M:ℝ) := by positivity
                                           nlinarith
              rw [add_div] at ht; linarith
          · have cz : cu = 1 := if_neg hh
            rcases ht with ht | ht
            · refine dz (Sg_z he ?_); rw [cz]
              have := lq i (c i - 1) (by omega)
              have e3 : ((c i - 1 : ℕ) : ℝ) / M = c i / M - 1 / M := by rw [Nat.cast_sub (cM i).1]; push_cast; rw [sub_div]
              rw [e3] at this; linarith
            · refine do' (Sg_o he ?_); rw [cz]; have := rq i (c i) h2; linarith
        · simp only [F]; rw [Function.update_of_ne hi]
          show Sg e 0 (c i / M) t - Sg e 1 ((c i + 1 : ℕ) / M) t = 0
          have a1 := lq i (c i) (hc i hi).1; have a2 := rq i (c i + 1) (hc i hi).2
          have e' : ((c i + 1 : ℕ) : ℝ) / M = c i / M + 1 / M := by push_cast; rw [add_div]
          have : 0 < 1 / (M:ℝ) := by positivity
          rcases ht with ht | ht
          · rw [Sg_z he (by linarith), Sg_z he (by rw [e']; linarith), sub_self]
          · rw [Sg_o he (by rw [e'] at a2; linarith), Sg_o he (by linarith), sub_self]
    have ip3 : Tendsto (fun N => ∏ j : Fin 2, ∫ t in I1, ψ (eps M (φ N)) (d.succAbove j) t) atTop (𝓝 (1 / M ^ 2)) := by
      have := tendsto_finset_prod Finset.univ fun (j : Fin 2) _ => lim_of (a := fun N => ∫ t in I1, ψ (eps M (φ N)) (d.succAbove j) t) M0 hφ fun N => ii _ (eps_p M0 _) (d.succAbove j)
      simpa [Fin.prod_univ_two, sq, mul_comm] using this
    have l2 : Tendsto (fun N => Ifl U d (Function.update (fun i => ph (eps M (φ N)) M (c i)) d (deriv (v (eps M (φ N))))) - Ifl U d (F (eps M (φ N)))) atTop (𝓝 0) :=
      lim_of M0 hφ fun N => by rw [sub_zero]; exact st _ (eps_p M0 _)
    have l3 := (h.add l2).add (ip3.const_mul (w (κ q) d))
    refine tendsto_nhds_unique (hA' d c) ?_
    rw [add_zero, zero_add, mul_one_div] at l3
    refine l3.congr fun N => ?_
    rw [← pv _ (eps_p M0 _) (eps_l M0 _)]; unfold AF; ring
end
end FH.QF
#print axioms FH.QF.mesh_field
