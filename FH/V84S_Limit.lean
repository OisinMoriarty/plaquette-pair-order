/-
V84S_Limit. One discrete limit for (H19) and (H22): m² bins on the circle,
densities at the left end of the bin of the event, shifted by ± J/m (and
± J/(2m) for the second density of (H19)), averaged over the signs. The
weights 1/4, 1/2, 1/4 come out as with the even mollifiers of the text.
-/
import FH.V84S_Grid
import FH.V84Z_Exact
import FH.V84J_Four

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84S
open FH.V84T FH.V84Z FH.V84J Function
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}

def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- density time of the bin k, in cells -/
def pt (J : ℝ) (m : ℕ) (c : ℝ) (b : Bool) (k : ℕ) : ℝ := wrap J (lft J (m^2) k + sgn b * (J / (m*c)))

theorem pt_mem {J : ℝ} (hJ : 0 < J) (m : ℕ) (c : ℝ) (b : Bool) (k : ℕ) : 0 ≤ pt J m c b k ∧ pt J m c b k ≤ J := by
  have h := wrap_abs hJ (lft J (m^2) k + sgn b * (J / (m*c)))
  have h0 : 0 ≤ pt J m c b k := mul_nonneg (Int.fract_nonneg _) hJ.le
  exact ⟨h0, (abs_of_nonneg h0 ▸ h : _)⟩

/-- before wrapping -/
def raw (J : ℝ) (m : ℕ) (c : ℝ) (b : Bool) (x : ℝ) : ℝ := lft J (m^2) (ix J (m^2) x) + sgn b * (J / (m*c))

theorem raw_tendsto {J x : ℝ} (hJ : 0 < J) (hx : 0 < x) (c : ℝ) (b : Bool) :
    Tendsto (fun m : ℕ => raw J m c b x) atTop (𝓝 x) := by
  have h1 := (lft_tendsto hJ hx).comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  have h2 : Tendsto (fun m : ℕ => J / (m*c)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (J/c))
    refine this.congr fun m => ?_
    rw [div_div, mul_comm]
  simpa [raw] using h1.add (h2.const_mul (sgn b))

theorem raw_side {J x c : ℝ} (hJ : 0 < J) (hx : 0 < x) (hc : 0 < c) (b : Bool) :
    ∀ᶠ m : ℕ in atTop, if b then x < raw J m c b x else raw J m c b x < x := by
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop ⌈c⌉₊] with m hm hmc
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcm : c < m := (Nat.le_ceil c).trans_lt (by exact_mod_cast hmc)
  obtain ⟨a1, a2⟩ := lft_near hJ (pow_pos hm 2) hx
  have hp : 0 < J / (m*c) := by positivity
  cases b with
  | false => simp only [raw, sgn]; simp; linarith
  | true =>
    simp only [raw, sgn, if_true, one_mul]
    have : J / ((m^2 : ℕ) : ℝ) < J / (m*c) := by
      push_cast
      rw [_root_.sq]
      exact div_lt_div_of_pos_left hJ (by positivity) (mul_lt_mul_of_pos_left hcm hm')
    linarith

theorem pt_raw {J x : ℝ} (hJ : 0 < J) (hx : 0 < x) (hx' : x < J) (c : ℝ) (b : Bool) :
    ∀ᶠ m : ℕ in atTop, pt J m c b (ix J (m^2) x) = raw J m c b x := by
  filter_upwards [(raw_tendsto hJ hx c b).eventually (Ioo_mem_nhds hx hx')] with m hm
  exact wrap_self hm.1.le hm.2

/-- all insertions bounded on the closed cell -/
theorem lord_bound (hY : Herm Y) (β : ℝ) {m : ℕ} (A : Fin m → Matrix n n ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ β) → ‖lord β Y A t‖ ≤ C := by
  have h (σ : Equiv.Perm (Fin m)) : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => β), ‖word β Y A σ t‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn (word_continuous hY β A σ).continuousOn
  choose C hC using h
  refine ⟨∑ σ, |C σ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  refine ((hC (srt t) t ⟨fun i => (ht i).1, fun i => (ht i).2⟩).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun σ => |C σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem word_diag (hY : Herm Y) (β s : ℝ) {m : ℕ} (A : Fin m → Matrix n n ℂ) (σ : Equiv.Perm (Fin m)) :
    word β Y A σ (fun _ => s) = (gexp β Y * (List.ofFn fun i => A (σ i)).prod).trace := by
  have h := tr_shift hY β s (List.ofFn fun i => (A (σ i), (0:ℝ)))
  rw [List.map_ofFn] at h
  have e : ((fun x : Matrix n n ℂ × ℝ => (x.1, x.2 + s)) ∘ fun i => (A (σ i), (0:ℝ))) =
      fun i => (A (σ i), s) := by funext i; simp
  rw [e] at h
  unfold word
  rw [h]
  unfold tr prodz
  rw [List.map_ofFn]
  congr 3
  congr 1
  funext i
  exact hz_zero hY _

variable {δ : ℝ}

/-- times of (H19), slots event, density, idle, density -/
def t3 (δ J : ℝ) (m : ℕ) (b b' : Bool) (t : ℝ) : Fin 4 → ℝ :=
  ![t, δ * pt J m 1 b (ix J (m^2) (t/δ)), 0, δ * pt J m 2 b' (ix J (m^2) (t/δ))]
/-- times of (H22), slots event, density, event, density -/
def t4 (δ J : ℝ) (m : ℕ) (b b' : Bool) (t t' : ℝ) : Fin 4 → ℝ :=
  ![t, δ * pt J m 1 b (ix J (m^2) (t/δ)), t', δ * pt J m 1 b' (ix J (m^2) (t'/δ))]

def avB (g : Bool → Bool → ℂ) : ℂ := (∑ b, ∑ b', g b b') / 4

theorem three_point (hY : Herm Y) (hδ : 0 < δ) {J : ℝ} (hJ : 0 < J) (W O : Matrix n n ℂ) {t : ℝ}
    (h0 : 0 < t) (h1 : t < δ * J) :
    Tendsto (fun m => avB fun b b' => lord (δ*J) Y ![O, W, 1, W] (t3 δ J m b b' t)) atTop
      (𝓝 (gexp (δ*J) Y * V84.tri W O).trace) := by
  have hx : 0 < t/δ := by positivity
  have hx' : t/δ < J := by rw [div_lt_iff₀ hδ]; linarith
  have et : δ * (t/δ) = t := by field_simp
  let a (m : ℕ) (c : ℝ) (b : Bool) := δ * raw J m c b (t/δ)
  have at' (c b) : Tendsto (fun m => a m c b) atTop (𝓝 t) := by
    simpa only [et] using (raw_tendsto hJ hx c b).const_mul δ
  have as (c : ℝ) (hc : 0 < c) (b : Bool) : ∀ᶠ m in atTop, if b then t < a m c b else a m c b < t := by
    refine (raw_side hJ hx hc b).mono fun m h => ?_
    cases b with
    | false =>
      have := mul_lt_mul_of_pos_left (show raw J m c false (t/δ) < t/δ by simpa using h) hδ
      rw [et] at this; simpa [a] using this
    | true =>
      have := mul_lt_mul_of_pos_left (show t/δ < raw J m c true (t/δ) by simpa using h) hδ
      rw [et] at this; simpa [a] using this
  have ab (b : Bool) : ∀ᶠ m in atTop, if b then a m 2 b < a m 1 b else a m 1 b < a m 2 b := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have h : J / (m*2) < J / (m*1) := div_lt_div_of_pos_left hJ (by positivity) (by linarith)
    cases b with
    | false =>
      have : raw J m 1 false (t/δ) < raw J m 2 false (t/δ) := by simp only [raw, sgn]; simp at h ⊢; linarith
      simpa [a] using mul_lt_mul_of_pos_left this hδ
    | true =>
      have : raw J m 2 true (t/δ) < raw J m 1 true (t/δ) := by simp only [raw, sgn]; simp at h ⊢; linarith
      simpa [a] using mul_lt_mul_of_pos_left this hδ
  have core (b b' : Bool) (σ : Equiv.Perm (Fin 3))
      (ho : ∀ᶠ m in atTop, StrictAnti (![a m 1 b, a m 2 b', t] ∘ σ)) :
      Tendsto (fun m => lord (δ*J) Y ![O, W, 1, W] (t3 δ J m b b' t)) atTop
        (𝓝 (gexp (δ*J) Y * (![W,W,O] (σ 0) * ![W,W,O] (σ 1) * ![W,W,O] (σ 2))).trace) := by
    have hw := (word_continuous hY (δ*J) ![W,W,O] σ).tendsto (fun _ => t)
    rw [word_diag hY] at hw
    have ht : Tendsto (fun m => ![a m 1 b, a m 2 b', t]) atTop (𝓝 (fun _ : Fin 3 => t)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · exact at' 1 b
      · exact at' 2 b'
      · exact tendsto_const_nhds
    have h := hw.comp ht
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
    rw [← mul_assoc (![W,W,O] (σ 0))] at h
    refine h.congr' ?_
    filter_upwards [ho, pt_raw hJ hx hx' 1 b, pt_raw hJ hx hx' 2 b'] with m h1 h2 h3
    have hinj : Injective (![a m 1 b, a m 2 b', t] : Fin 3 → ℝ) := by
      have := h1.injective.comp σ.symm.injective
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
    have e1 : (t3 δ J m b b' t) ∘ (![1,3,0] : Fin 3 → Fin 4) = ![a m 1 b, a m 2 b', t] := by
      funext i
      fin_cases i
      · change δ * _ = _; rw [h2]; rfl
      · change δ * _ = _; rw [h3]; rfl
      · rfl
    have e2 : (![O, W, 1, W] : Fin 4 → Matrix n n ℂ) ∘ (![1,3,0] : Fin 3 → Fin 4) = ![W,W,O] := by
      funext i; fin_cases i <;> rfl
    rw [lord_sub hY (δ*J) (ι := ![1,3,0]) (by decide) (fun i hi => by
      fin_cases i
      · exact (hi ⟨2, rfl⟩).elim
      · exact (hi ⟨0, rfl⟩).elim
      · rfl
      · exact (hi ⟨1, rfl⟩).elim) (by rw [e1]; exact hinj), e1, e2, tord_eq _ _ _ σ h1]
    rfl
  have q := quad3_sum (δ*J) Y W O
  rw [← q]
  have h11 := core true true 1 (by
    filter_upwards [as 2 two_pos true, ab true] with m h1 h2
    exact anti3 (by simpa using h2) (by simpa using h1))
  have h10 := core true false ⟨![0,2,1], ![0,2,1], by decide, by decide⟩ (by
    filter_upwards [as 1 one_pos true, as 2 two_pos false] with m h1 h2
    exact anti3 (by simpa using h1) (by simpa using h2))
  have h01 := core false true ⟨![1,2,0], ![2,0,1], by decide, by decide⟩ (by
    filter_upwards [as 1 one_pos false, as 2 two_pos true] with m h1 h2
    exact anti3 (by simpa using h2) (by simpa using h1))
  have h00 := core false false ⟨![2,1,0], ![2,1,0], by decide, by decide⟩ (by
    filter_upwards [as 2 two_pos false, ab false] with m h1 h2
    exact anti3 (by simpa using h1) (by simpa using h2))
  refine (((h00.add h01).add h10).add h11).div_const 4 |>.congr fun m => ?_
  unfold avB
  simp only [Fintype.sum_bool]
  ring

theorem four_point (hY : Herm Y) (hδ : 0 < δ) {J : ℝ} (hJ : 0 < J) (W I W' I' : Matrix n n ℂ) {t t' : ℝ}
    (h0 : 0 < t) (h1 : t < δ * J) (h0' : 0 < t') (h1' : t' < δ * J) (hn : t ≠ t') :
    Tendsto (fun m => avB fun b b' => lord (δ*J) Y ![I, W, I', W'] (t4 δ J m b b' t t')) atTop
      (𝓝 (pairv (δ*J) Y (sym W I) (sym W' I') t t')) := by
  let a (m : ℕ) (b : Bool) (t : ℝ) := δ * raw J m 1 b (t/δ)
  have fact (t : ℝ) (h0 : 0 < t) (h1 : t < δ * J) (b : Bool) : Tendsto (fun m => a m b t) atTop (𝓝 t) ∧
      (∀ᶠ m in atTop, (a m b t - t ≠ 0 ∧ decide (0 < a m b t - t) = b)) ∧
      ∀ᶠ m in atTop, δ * pt J m 1 b (ix J (m^2) (t/δ)) = a m b t := by
    have hx : 0 < t/δ := by positivity
    have hx' : t/δ < J := by rw [div_lt_iff₀ hδ]; linarith
    have et : δ * (t/δ) = t := by field_simp
    refine ⟨by simpa only [et] using (raw_tendsto hJ hx 1 b).const_mul δ, ?_,
      (pt_raw hJ hx hx' 1 b).mono fun m h => by rw [h]⟩
    refine (raw_side hJ hx one_pos b).mono fun m h => ?_
    cases b with
    | false =>
      have := mul_lt_mul_of_pos_left (show raw J m 1 false (t/δ) < t/δ by simpa using h) hδ
      rw [et] at this
      have h' : a m false t < t := this
      exact ⟨(sub_neg.mpr h').ne, decide_eq_false (by linarith)⟩
    | true =>
      have := mul_lt_mul_of_pos_left (show t/δ < raw J m 1 true (t/δ) by simpa using h) hδ
      rw [et] at this
      have h' : t < a m true t := this
      exact ⟨(sub_pos.mpr h').ne', decide_eq_true (by linarith)⟩
  have hp : 0 < |t-t'|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  have near (s : ℝ) (h0 : 0 < s) (h1 : s < δ * J) (b : Bool) : ∀ᶠ m in atTop, |a m b s - s| < |t-t'|/2 := by
    have := (fact s h0 h1 b).1.sub_const s
    rw [sub_self] at this
    exact this.abs.eventually_lt_const (by simpa using hp)
  have core (b b' : Bool) : Tendsto (fun m => lord (δ*J) Y ![I, W, I', W'] (t4 δ J m b b' t t')) atTop
      (𝓝 (word (δ*J) Y ![W, I, W', I'] (perm4 (decide (t' < t)) b b') ![t, t, t', t'])) := by
    have ht : Tendsto (fun m => ![a m b t, t, a m b' t', t']) atTop (𝓝 (![t,t,t',t'] : Fin 4 → ℝ)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · exact (fact t h0 h1 b).1
      · exact tendsto_const_nhds
      · exact (fact t' h0' h1' b').1
      · exact tendsto_const_nhds
    refine (((word_continuous hY (δ*J) ![W, I, W', I'] (perm4 (decide (t' < t)) b b')).tendsto _).comp ht).congr' ?_
    filter_upwards [(fact t h0 h1 b).2.1, (fact t' h0' h1' b').2.1, (fact t h0 h1 b).2.2,
      (fact t' h0' h1' b').2.2, near t h0 h1 b, near t' h0' h1' b'] with m k1 k2 k3 k4 k5 k6
    have ho := perm4_anti hn k1.1 k2.1 k5 k6
    rw [k1.2, k2.2, add_sub_cancel, add_sub_cancel] at ho
    have hinj : Injective (![a m b t, t, a m b' t', t'] : Fin 4 → ℝ) := by
      have := ho.injective.comp (perm4 (decide (t' < t)) b b').symm.injective
      rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
    have e1 : (t4 δ J m b b' t t') ∘ (![1,0,3,2] : Fin 4 → Fin 4) = ![a m b t, t, a m b' t', t'] := by
      funext i
      fin_cases i
      · exact k3
      · rfl
      · exact k4
      · rfl
    have e2 : (![I, W, I', W'] : Fin 4 → Matrix n n ℂ) ∘ (![1,0,3,2] : Fin 4 → Fin 4) = ![W, I, W', I'] := by
      funext i; fin_cases i <;> rfl
    rw [lord_sub hY (δ*J) (ι := ![1,0,3,2]) (by decide) (fun i hi => by
      fin_cases i
      · exact (hi ⟨1, rfl⟩).elim
      · exact (hi ⟨0, rfl⟩).elim
      · exact (hi ⟨3, rfl⟩).elim
      · exact (hi ⟨2, rfl⟩).elim) (by rw [e1]; exact hinj), e1, e2, tord_eq _ _ _ _ ho]
    rfl
  have q := quad4_sum hY (δ*J) W I W' I' t t'
  rw [← q]
  refine (((core false false).add (core false true)).add (core true false)).add (core true true)
    |>.div_const 4 |>.congr fun m => ?_
  unfold avB
  simp only [Fintype.sum_bool]
  ring
end FH.V84S
#print axioms FH.V84S.three_point
#print axioms FH.V84S.four_point
