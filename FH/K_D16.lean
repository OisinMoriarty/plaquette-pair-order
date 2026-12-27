/-
FH.K_D16: **Lemma D.16(i): what does not need a kernel estimate is proved**: every `q_j` is convex (Hölder for each kernel, supremum over the walls, limit along the run), and all assertions about `q = lim q_j`
(convexity, the bounds, locally uniform convergence) follow from those about the `q_j`. Left (`J16`): the two bounds of `q_j` ((GP) with B.7(2); P+) and `q_j ≤ q_{j+1}` (B.7(2)), with ONE upper constant.
No axioms, no `sorry`.
-/
import FH.HX_WO
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.K
open FH FH.HX.Sh FH.P

/-! ## Hölder for one kernel of FH.Core -/
theorem wt_measb {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) (g : ℝ) (b : Fin 3 → ℝ) (Q : Box) (e : Ext) (w w' : Word) (pres : List Timed) (n : ℕ) (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => weight S.P g b (PhiOn S.Φ Q e) Q w w' pres ts ev := by
  classical
  have tA : TameA fun ts : Fin n → ℝ => allActs pres ts ev := ((TameA.const pres).append (TameA.ofFn fun i => ((ev i).units, (ev i).isPin))).chron
  have oc := tA.occ w (fun v => (count Q.sites v : ℝ)) Q.t0 Q.t1
  unfold weight
  have cu : Measurable fun ts : Fin n → ℝ => ∑ i, b i * current S.P Q ev (occupation Q w (allActs pres ts ev)) i := by
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    unfold current; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact measurable_const
    · exact measurable_const
    · exact oc.sub measurable_const
  refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp (((measurable_const.mul oc).add cu).add (phiOn_tame hP hΦ tA Q e w))))) measurable_const
  have := (tA.run w (β := Prop) fun o => (∀ i, (ev i).ok Q.sites) ∧ ∃ v, o = some v ∧ ∀ x ∈ Q.sites, v x = w' x)
  exact measurableSet_setOf.2 this
theorem exp_cvx {α β A B k u v : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) (hk : 0 ≤ k) :
    k * Real.exp (α * u + β * v) ≤ Real.exp (α * A + β * B) * (α * Real.exp (-A) * (k * Real.exp u) + β * Real.exp (-B) * (k * Real.exp v)) := by
  have h := convexOn_exp.2 (Set.mem_univ (u - A)) (Set.mem_univ (v - B)) ha hb hab
  simp only [smul_eq_mul] at h
  have e : Real.exp (α * u + β * v) = Real.exp (α * A + β * B) * Real.exp (α * (u - A) + β * (v - B)) := by rw [← Real.exp_add]; congr 1; ring
  have e1 : Real.exp (u - A) = Real.exp (-A) * Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (v - B) = Real.exp (-B) * Real.exp v := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2] at h
  rw [e]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos (α * A + β * B)).le) hk
  linarith
theorem amp_nn (P : Params) {g : ℝ} (hg : 0 ≤ g) (e : FreeEvent) : 0 ≤ amplitude P g e := by
  have := P.hτ; cases e <;> simp only [amplitude] <;> positivity
theorem wt_cvx (P : Params) {g : ℝ} (hg : 0 ≤ g) {x y : Fin 3 → ℝ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) (A B : ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g (α • x + β • y) Φ Q w w' pres ts ev ≤ ENNReal.ofReal (Real.exp (α * A + β * B)) *
      (ENNReal.ofReal (α * Real.exp (-A)) * weight P g x Φ Q w w' pres ts ev + ENNReal.ofReal (β * Real.exp (-B)) * weight P g y Φ Q w w' pres ts ev) := by
  classical
  unfold weight; dsimp only
  split_ifs with h
  · have k0 : 0 ≤ ∏ i, amplitude P g (ev i) := Finset.prod_nonneg fun i _ => amp_nn P hg _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (exp_cvx ha hb hab k0))
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    linear_combination (-(P.τ * P.μ * occupation Q w (allActs pres ts ev)) - Φ ⟨w, allActs pres ts ev⟩) * hab
  · exact zero_le _
/-- `log Z` is convex in the field, in the form with upper bounds -/
theorem zfree_cvx {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) {x y : Fin 3 → ℝ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) {A B : ℝ} {e : Ext} {Q : Box} {lam : Record}
    (h1 : Zfree S x e Q lam ≤ ENNReal.ofReal (Real.exp A)) (h2 : Zfree S y e Q lam ≤ ENNReal.ofReal (Real.exp B)) : Zfree S (α • x + β • y) e Q lam ≤ ENNReal.ofReal (Real.exp (α * A + β * B)) := by
  set c := ENNReal.ofReal (Real.exp (α * A + β * B)) with hc
  set a := ENNReal.ofReal (α * Real.exp (-A)) with haa
  set b := ENNReal.ofReal (β * Real.exp (-B)) with hbb
  have key : Zfree S (α • x + β • y) e Q lam ≤ c * (a * Zfree S x e Q lam + b * Zfree S y e Q lam) := by
    unfold Zfree Zcirc kernel
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun ev => ?_
    have m := fun z => wt_measb hP hΦ 0 z Q e lam.wlo lam.whi lam.timed n ev
    rw [← lintegral_const_mul _ (m x), ← lintegral_const_mul _ (m y), ← lintegral_add_left ((m x).const_mul _), ← lintegral_const_mul _ (((m x).const_mul _).add ((m y).const_mul _))]
    exact lintegral_mono fun ts => wt_cvx S.P le_rfl ha hb hab A B _ Q _ _ _ ts ev
  refine key.trans ?_
  have u1 : a * Zfree S x e Q lam ≤ ENNReal.ofReal α := by
    refine (mul_le_mul_left' h1 _).trans (le_of_eq ?_)
    rw [haa, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  have u2 : b * Zfree S y e Q lam ≤ ENNReal.ofReal β := by
    refine (mul_le_mul_left' h2 _).trans (le_of_eq ?_)
    rw [hbb, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; simp
  calc _ ≤ c * (ENNReal.ofReal α + ENNReal.ofReal β) := mul_le_mul_left' (add_le_add u1 u2) _
    _ = c := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, mul_one]
theorem up_iff {Z : ℝ≥0∞} {x : ℝ} : logZ Z ≤ (x : EReal) ↔ Z ≤ ENNReal.ofReal (Real.exp x) := by
  unfold logZ
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · have p : 0 < Z.toReal := ENNReal.toReal_pos h0 h1
    rw [EReal.coe_le_coe_iff, Real.log_le_iff_le_exp p, ← ENNReal.le_ofReal_iff_toReal_le h1 (Real.exp_pos _).le]
theorem sup_cvx {S : State} (hP : PotOk S.P S.Φ) (hΦ : DR.MeasOk S.Φ) {str : ℝ} {Q : Box} {x y : V3_D} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hab : α + β = 1) {A B : ℝ}
    (h1 : openSup S str Q x ≤ (A : EReal)) (h2 : openSup S str Q y ≤ (B : EReal)) : openSup S str Q (α • x + β • y) ≤ ((α * A + β * B : ℝ) : EReal) := by
  unfold openSup at *
  refine iSup₂_le fun lam hl => ?_
  exact up_iff.2 (zfree_cvx hP hΦ ha hb hab (up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted str Q lam) => logZ (Zfree S x .open_ Q lam)) lam hl).trans h1))
    (up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted str Q lam) => logZ (Zfree S y .open_ Q lam)) lam hl).trans h2)))

/-! ## The limits -/
variable {A : PriorPreds} {P₀ : Params} {c : DConst}
theorem Qj_vol (R : ℝ) (j : ℕ) : 0 < (Qj R j).vol := by
  unfold Qj Box.vol cubeBox
  have : 0 < max (dIdx R j) 1 := by omega
  have : 0 < b₀ := by norm_num [b₀]
  positivity
/-- **convexity of `q_j`** (D.16(i)), no kernel estimate -/
theorem qj_cvx (R : Run A P₀ c) (hM : ∀ n, DR.MeasOk (R.S n).Φ) {j : ℕ} {f : V3_D → ℝ} (h : ∀ z, QjLim R j z (f z)) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := (((h x (ε / 2) (by linarith)).and (h y (ε / 2) (by linarith))).and (h (α • x + β • y) (ε / 2) (by linarith))).exists
  have R1 := R.one n
  have a0 : 0 < aR (R.S n).P (R.D n) := Real.rpow_pos_of_pos (by linarith) _
  have v0 := Qj_vol (R.D n) j
  have k := sup_cvx (R.ok n).pot (hM n) ha hb hab h1.2 h2.2
  have e : aR (R.S n).P (R.D n) • (α • x + β • y) = α • aR (R.S n).P (R.D n) • x + β • aR (R.S n).P (R.D n) • y := by module
  have k2 := h3.1
  rw [e] at k2
  have k3 := EReal.coe_le_coe_iff.1 (k2.trans k)
  set a := aR (R.S n).P (R.D n)
  set V := (Qj (R.D n) j).vol
  have p : 0 < a ^ 2 * V := by positivity
  have k4 : a ^ 2 * V * f (α • x + β • y) ≤ a ^ 2 * V * (α * f x + β * f y + ε) := by
    have hb' : β = 1 - α := by linarith
    subst hb'; nlinarith
  exact le_of_mul_le_mul_left k4 p
theorem cvx_lim {f : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {j₀ : ℕ} (h : ∀ j ≥ j₀, ConvexOn ℝ Set.univ (f j)) (l : ∀ z, Tendsto (fun j => f j z) atTop (𝓝 (q z))) : ConvexOn ℝ Set.univ q := by
  refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (l _) (((l x).const_smul α).add ((l y).const_smul β)) ((eventually_ge_atTop j₀).mono fun j hj => (h j hj).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
theorem sq_norm {z : V3_D} {r : ℝ} (h : ‖z‖ ≤ r) : V3_D.sq z ≤ 3 * r ^ 2 := by
  have t : ∀ i, z i ^ 2 ≤ r ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm z i).trans h) 2
  unfold V3_D.sq; rw [Fin.sum_univ_three]; linarith [t 0, t 1, t 2]
theorem cvx_lip {f : V3_D → ℝ} (hf : ConvexOn ℝ Set.univ f) {C r : ℝ} (hC : 0 ≤ C) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ C * V3_D.sq z) {x y : V3_D} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    f y - f x ≤ C * (3 * (r + 1) ^ 2) * ‖y - x‖ := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  set t := ‖y - x‖ with ht
  have t0 : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set y' := y + t⁻¹ • (y - x) with hy'
  have ny : ‖y'‖ ≤ r + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hy (le_of_eq ?_))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg t0.le, ← ht]; exact inv_mul_cancel₀ t0.ne'
  have e : y = (1 / (1 + t)) • x + (t / (1 + t)) • y' := by
    rw [hy']; ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  have k := hf.2 (Set.mem_univ x) (Set.mem_univ y') (show 0 ≤ 1 / (1 + t) by positivity) (show 0 ≤ t / (1 + t) by positivity) (by field_simp)
  rw [← e] at k
  simp only [smul_eq_mul] at k
  have G : f y' ≤ C * (3 * (r + 1) ^ 2) := (h1 _).trans (mul_le_mul_of_nonneg_left (sq_norm ny) hC)
  have a1 : 1 / (1 + t) * f x ≤ f x := mul_le_of_le_one_left (h0 x) (by rw [div_le_one (by positivity)]; linarith)
  have a2 : t / (1 + t) * f y' ≤ t * f y' := mul_le_mul_of_nonneg_right (div_le_self t0.le (by linarith)) (h0 _)
  have a3 := mul_le_mul_of_nonneg_left G t0.le
  linarith
/-- **locally uniform convergence** (Lemma E.2 for functions that converge at every point) -/
theorem loc_unif {f : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {C : ℝ} {j₀ : ℕ} (hC : 0 ≤ C) (h : ∀ j ≥ j₀, ConvexOn ℝ Set.univ (f j)) (h0 : ∀ j ≥ j₀, ∀ z, 0 ≤ f j z ∧ f j z ≤ C * V3_D.sq z)
    (l : ∀ z, Tendsto (fun j => f j z) atTop (𝓝 (q z))) : ∀ r > 0, ∀ ε > 0, ∃ j₁, ∀ j ≥ j₁, ∀ z, V3_D.sq z ≤ r → |f j z - q z| ≤ ε := by
  intro r hr ε hε
  have qc := cvx_lim h l
  have q0 : ∀ z, 0 ≤ q z ∧ q z ≤ C * V3_D.sq z := fun z => ⟨ge_of_tendsto (l z) ((eventually_ge_atTop j₀).mono fun j hj => (h0 j hj z).1), le_of_tendsto (l z) ((eventually_ge_atTop j₀).mono fun j hj => (h0 j hj z).2)⟩
  set ρ := Real.sqrt r
  have nz : ∀ z, V3_D.sq z ≤ r → ‖z‖ ≤ ρ := fun z hz => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ((Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hz)
  set L := C * (3 * (ρ + 1) ^ 2)
  have L0 : 0 ≤ L := by positivity
  set δ := ε / (3 * (L + 1))
  have δ0 : 0 < δ := by positivity
  have Lδ : L * δ ≤ ε / 3 := by
    have : (L + 1) * δ = ε / 3 := by simp only [δ]; field_simp
    nlinarith
  have lip : ∀ {g : V3_D → ℝ}, ConvexOn ℝ Set.univ g → (∀ z, 0 ≤ g z ∧ g z ≤ C * V3_D.sq z) → ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖y - x‖ ≤ δ → |g y - g x| ≤ ε / 3 := fun {g} hg hb x y hx hy hd => by
    have a := cvx_lip hg hC (fun z => (hb z).1) (fun z => (hb z).2) hx hy
    have b := cvx_lip hg hC (fun z => (hb z).1) (fun z => (hb z).2) hy hx
    rw [norm_sub_rev] at b
    have := mul_le_mul_of_nonneg_left hd L0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hc⟩ := (isCompact_closedBall (0 : V3_D) ρ).elim_nhds_subcover (fun x => Metric.ball x δ) fun x _ => Metric.ball_mem_nhds x δ0
  have ev : ∀ᶠ j in atTop, ∀ x ∈ t, |f j x - q x| ≤ ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro x _
    have := (tendsto_iff_dist_tendsto_zero.1 (l x)).eventually (ge_mem_nhds (show 0 < ε / 3 by linarith))
    simpa [Real.dist_eq] using this
  obtain ⟨j₁, hj⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop j₀))
  refine ⟨j₁, fun j hj1 z hz => ?_⟩
  obtain ⟨a, b⟩ := hj j hj1
  have zz := nz z hz
  obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.1 (hc (mem_closedBall_zero_iff.2 zz))
  have hd : ‖z - x‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hd).le
  have nx := mem_closedBall_zero_iff.1 (ht x hx)
  have u1 := abs_le.1 (lip (h j b) (h0 j b) x z nx zz hd)
  have u2 := abs_le.1 (lip qc q0 x z nx zz hd)
  have u3 := abs_le.1 (a x hx)
  exact abs_le.2 ⟨by linarith [u1.1, u2.2, u3.1], by linarith [u1.2, u2.1, u3.2]⟩

/-- **what is left of D.16(i)**: lower bound ((GP), B.7(2)), upper bound (P+; `C_q`), monotonicity in `j` (B.7(2)) -/
def J16 (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (cper Cq : ℝ) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∃ j₀, ∀ j ≥ j₀, ∀ z, cper * V3_D.sq z ≤ qj j z ∧ qj j z ≤ Cq * V3_D.sq z ∧ qj j z ≤ qj (j + 1) z
theorem d16_of {Ok : State → ℝ → Prop} (hM : ∀ S D, Ok S D → DR.MeasOk S.Φ) {cper Cq : ℝ} (hc : 0 < cper) (h : J16 A P₀ c Ok cper Cq) : D_16_ig A P₀ c Ok cper Cq Cq := by
  intro R hOk qj q hq
  obtain ⟨j₀, H⟩ := h R hOk qj q hq
  obtain ⟨⟨j₁, L⟩, l⟩ := hq
  have sq0 : ∀ z, 0 ≤ V3_D.sq z := fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have C0 : 0 ≤ Cq := by
    have := H j₀ le_rfl (Pi.single 0 1)
    have e : V3_D.sq (Pi.single 0 1) = 1 := by simp [V3_D.sq, Fin.sum_univ_three]
    rw [e] at this; linarith [this.1, this.2.1]
  have cv : ∀ j ≥ max j₀ j₁, ConvexOn ℝ Set.univ (qj j) := fun j hj => qj_cvx R (fun n => hM _ _ (hOk n)) (L j (le_of_max_le_right hj))
  have bd : ∀ j ≥ max j₀ j₁, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ Cq * V3_D.sq z := fun j hj z => ⟨(mul_nonneg hc.le (sq0 z)).trans (H j (le_of_max_le_left hj) z).1, (H j (le_of_max_le_left hj) z).2.1⟩
  have ub : ∀ z, q z ≤ Cq * V3_D.sq z := fun z => le_of_tendsto (l z) ((eventually_ge_atTop j₀).mono fun j hj => (H j hj z).2.1)
  exact ⟨max j₀ j₁, fun j hj => ⟨fun z => ⟨(H j (le_of_max_le_left hj) z).1, (bd j hj z).2, (bd j hj z).2, (H j (le_of_max_le_left hj) z).2.2⟩, cv j hj⟩, cvx_lim cv l,
    fun z => ⟨ge_of_tendsto (l z) ((eventually_ge_atTop j₀).mono fun j hj => (H j hj z).1), ub z, ub z⟩, loc_unif C0 cv bd l⟩
#print axioms d16_of
#print axioms qj_cvx
end FH.K
