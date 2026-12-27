/-
FH.K_DB: the laminate of Lemma D.15 in one box: `φ = min(ψ, δ·saw(ν·x/δ))`, `ψ` = distance to the faces, and the field `∇φ × (d × ν)`. It is weakly divergence free, vanishes off the box, and equals
`(1-λ)d` or `-λd` in the interior away from the planes `ν·x/δ ∈ ℤ`, `∈ λ+ℤ`. No cutoff function is needed. No axioms, no `sorry`.
-/
import FH.K_DA
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Filter Topology
noncomputable section
namespace FH.K
open FH

def saw (l s : ℝ) : ℝ := min ((1 - l) * Int.fract s) (l * (1 - Int.fract s))
variable {l : ℝ}
theorem saw_nn (h0 : 0 ≤ l) (h1 : l ≤ 1) (s : ℝ) : 0 ≤ saw l s :=
  le_min (mul_nonneg (by linarith) (Int.fract_nonneg s)) (mul_nonneg h0 (by linarith [Int.fract_lt_one s]))
theorem saw_le (h0 : 0 ≤ l) (h1 : l ≤ 1) (s : ℝ) : saw l s ≤ 1 / 4 := by
  have a := min_le_left ((1 - l) * Int.fract s) (l * (1 - Int.fract s))
  have b := min_le_right ((1 - l) * Int.fract s) (l * (1 - Int.fract s))
  unfold saw; nlinarith [sq_nonneg (l - 1 / 2)]
theorem min_lip {a b a' b' r : ℝ} (h1 : |a - a'| ≤ r) (h2 : |b - b'| ≤ r) : |min a b - min a' b'| ≤ r := (abs_min_sub_min_le_max a b a' b').trans (max_le h1 h2)
theorem saw_lip (h0 : 0 ≤ l) (h1 : l ≤ 1) (s t : ℝ) : |saw l s - saw l t| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this t s (by linarith)
  have fs := Int.fract_nonneg s; have ft := Int.fract_nonneg t
  have fs' := Int.fract_lt_one s
  have es := Int.self_sub_floor s; have et := Int.self_sub_floor t
  rcases (Int.floor_mono hst).lt_or_eq with h | h
  · have hz : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    have a1 : saw l s ≤ t - s := (min_le_right _ _).trans (by nlinarith)
    have a2 : saw l t ≤ t - s := (min_le_left _ _).trans (by nlinarith)
    rw [abs_sub_comm s, abs_of_nonneg (by linarith : 0 ≤ t - s), abs_le]
    constructor <;> linarith [saw_nn h0 h1 s, saw_nn h0 h1 t]
  · have e : Int.fract s - Int.fract t = s - t := by rw [← es, ← et, h]; ring
    refine min_lip ?_ ?_
    · rw [← mul_sub, e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - l)]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [← mul_sub, show (1 - Int.fract s) - (1 - Int.fract t) = -(s - t) by linarith, abs_mul, abs_neg, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h1
theorem saw_cont (h0 : 0 ≤ l) (h1 : l ≤ 1) : Continuous (saw l) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by simpa [Real.dist_eq] using saw_lip h0 h1 s t).continuous
theorem fract_near {s : ℝ} (h : Int.fract s ≠ 0) : ∀ᶠ t : ℝ in 𝓝 s, Int.fract t = t - (⌊s⌋ : ℝ) := by
  have hs : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) fun e => h (by rw [← Int.self_sub_floor, ← e]; simp)
  filter_upwards [Ioo_mem_nhds hs (Int.lt_floor_add_one s)] with t ht
  rw [Int.fract, Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩]
theorem saw_d1 {s : ℝ} (h : Int.fract s ≠ 0) (hl : Int.fract s < l) : HasDerivAt (saw l) (1 - l) s := by
  have e : saw l =ᶠ[𝓝 s] fun t => (1 - l) * (t - ⌊s⌋) := by
    have hs := Int.self_sub_floor s
    filter_upwards [fract_near h, gt_mem_nhds (show s < ⌊s⌋ + l by linarith)] with t h1 h2
    unfold saw; rw [h1]; exact min_eq_left (by nlinarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  simpa using ((hasDerivAt_id s).sub_const (⌊s⌋ : ℝ)).const_mul (1 - l)
theorem saw_d2 {s : ℝ} (h : Int.fract s ≠ 0) (hl : l < Int.fract s) : HasDerivAt (saw l) (-l) s := by
  have e : saw l =ᶠ[𝓝 s] fun t => l * (1 - (t - ⌊s⌋)) := by
    have hs := Int.self_sub_floor s
    filter_upwards [fract_near h, lt_mem_nhds (show (⌊s⌋ : ℝ) + l < s by linarith)] with t h1 h2
    unfold saw; rw [h1]; exact min_eq_right (by nlinarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  simpa using (((hasDerivAt_id s).sub_const (⌊s⌋ : ℝ)).const_sub 1).const_mul l
theorem saw_off : OffC (saw l) := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)) ∪ Set.range (fun n : ℤ => (n : ℝ) + l), (Set.countable_range _).union (Set.countable_range _), fun s hs => ?_⟩
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hs
  have h0 : Int.fract s ≠ 0 := fun h => hs.1 ⌊s⌋ (by linarith [Int.self_sub_floor s])
  have h1 : Int.fract s ≠ l := fun h => hs.2 ⌊s⌋ (by linarith [Int.self_sub_floor s])
  rcases lt_or_gt_of_ne h1 with h | h
  · exact (saw_d1 h0 h).differentiableAt
  · exact (saw_d2 h0 h).differentiableAt

/-! ## The potential -/
/-- three properties of a function on a line -/
structure L1 (g : ℝ → ℝ) : Prop where
  lip : ∀ s t, |g s - g t| ≤ |s - t|
  off : OffC g
theorem L1.cont {g : ℝ → ℝ} (h : L1 g) : Continuous g := (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by simpa [Real.dist_eq] using h.lip s t).continuous
theorem L1.min {f g : ℝ → ℝ} (hf : L1 f) (hg : L1 g) : L1 fun t => min (f t) (g t) := ⟨fun s t => min_lip (hf.lip s t) (hg.lip s t), hf.off.min hg.off hf.cont hg.cont⟩
theorem L1.const (c : ℝ) : L1 fun _ => c := ⟨fun s t => by simp, .of_diff (differentiable_const _)⟩
theorem L1.max {f g : ℝ → ℝ} (hf : L1 f) (hg : L1 g) : L1 fun t => max (f t) (g t) := ⟨fun s t => (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hf.lip s t) (hg.lip s t)), hf.off.max hg.off hf.cont hg.cont⟩
theorem L1.sub {f : ℝ → ℝ} (hf : L1 f) (c : ℝ) : L1 fun t => f t - c := ⟨fun s t => by simpa using hf.lip s t, by obtain ⟨S, a, b⟩ := hf.off; exact ⟨S, a, fun t ht => (b t ht).sub_const c⟩⟩
theorem L1.rsub {f : ℝ → ℝ} (hf : L1 f) (c : ℝ) : L1 fun t => c - f t := ⟨fun s t => by rw [show c - f s - (c - f t) = -(f s - f t) by ring, abs_neg]; exact hf.lip s t, by obtain ⟨S, a, b⟩ := hf.off; exact ⟨S, a, fun t ht => (b t ht).const_sub c⟩⟩
theorem L1.upd (x : V3_D) (i k : Fin 3) : L1 fun t => Function.update x i t k := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self]; exact ⟨fun s t => le_rfl, .of_diff differentiable_id⟩
  · simp only [Function.update_of_ne h]; exact .const _

/-- distance to the faces, in the sup norm, cut at `0` -/
def psi (lo hi x : V3_D) : ℝ := max 0 (min (min (x 0 - lo 0) (hi 0 - x 0)) (min (min (x 1 - lo 1) (hi 1 - x 1)) (min (x 2 - lo 2) (hi 2 - x 2))))
theorem psi_L1 (lo hi x : V3_D) (i : Fin 3) : L1 fun t => psi lo hi (Function.update x i t) := by
  have u := L1.upd x i
  exact (L1.const 0).max ((((u 0).sub _).min ((u 0).rsub _)).min ((((u 1).sub _).min ((u 1).rsub _)).min (((u 2).sub _).min ((u 2).rsub _))))
theorem psi_cont (lo hi : V3_D) : Continuous (psi lo hi) := by unfold psi; fun_prop
theorem psi_ge {lo hi x : V3_D} {r : ℝ} (h : ∀ i, r ≤ x i - lo i ∧ r ≤ hi i - x i) : r ≤ psi lo hi x :=
  le_max_of_le_right (le_min (le_min (h 0).1 (h 0).2) (le_min (le_min (h 1).1 (h 1).2) (le_min (h 2).1 (h 2).2)))
theorem psi_zero {lo hi x : V3_D} (h : ¬ ∀ i, lo i < x i ∧ x i < hi i) : psi lo hi x = 0 := by
  refine max_eq_left ?_
  by_contra hn
  push_neg at hn
  simp only [lt_min_iff] at hn
  exact h fun i => by fin_cases i <;> constructor <;> simp <;> linarith [hn.1.1, hn.1.2, hn.2.1.1, hn.2.1.2, hn.2.2.1, hn.2.2.2]

def lamP (l δ : ℝ) (ν lo hi x : V3_D) : ℝ := min (psi lo hi x) (δ * saw l (dot3_D ν x / δ))
theorem dot_upd (ν x : V3_D) (i : Fin 3) (t : ℝ) : dot3_D ν (Function.update x i t) = ν i * t + (dot3_D ν x - ν i * x i) := by
  unfold dot3_D; simp only [Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring
variable {δ : ℝ} {ν lo hi : V3_D}
theorem saw_L1 (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) (hν : ∀ i, |ν i| ≤ 1) (x : V3_D) (i : Fin 3) : L1 fun t => δ * saw l (dot3_D ν (Function.update x i t) / δ) := by
  constructor
  · intro s t
    rw [← mul_sub, abs_mul, abs_of_pos hδ]
    calc _ ≤ δ * |dot3_D ν (Function.update x i s) / δ - dot3_D ν (Function.update x i t) / δ| := mul_le_mul_of_nonneg_left (saw_lip h0 h1 _ _) hδ.le
      _ = |ν i| * |s - t| := by rw [dot_upd, dot_upd, ← sub_div, abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne', ← abs_mul]; congr 1; ring
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (hν i)
  · have := (saw_off (l := l)).affine (ν i / δ) ((dot3_D ν x - ν i * x i) / δ)
    obtain ⟨S, a, b⟩ := this
    refine ⟨S, a, fun t ht => ?_⟩
    have e : (fun t => δ * saw l (dot3_D ν (Function.update x i t) / δ)) = fun t => δ * saw l (ν i / δ * t + (dot3_D ν x - ν i * x i) / δ) := by
      funext t; rw [dot_upd]; congr 2; ring
    rw [e]; exact (b t ht).const_mul δ
theorem dot_cont (ν : V3_D) : Continuous (dot3_D ν) := by unfold dot3_D; fun_prop
theorem lamP_nice (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) (hν : ∀ i, |ν i| ≤ 1) : Nice (lamP l δ ν lo hi) 1 := by
  have L := fun x i => (psi_L1 lo hi x i).min (saw_L1 h0 h1 hδ hν x i)
  refine ⟨(psi_cont lo hi).min (continuous_const.mul ((saw_cont h0 h1).comp ((dot_cont ν).div_const δ))), fun i x => ?_, fun i x => (L x i).off⟩
  have := norm_deriv_le_of_lip' (f := fun t => lamP l δ ν lo hi (Function.update x i t)) (x₀ := x i) (C := 1) zero_le_one (Eventually.of_forall fun t => by rw [one_mul]; exact (L x i).lip t (x i))
  exact this
theorem lamP_zero (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) {x : V3_D} (h : ¬ ∀ i, lo i < x i ∧ x i < hi i) : lamP l δ ν lo hi x = 0 := by
  unfold lamP; rw [psi_zero h]; exact min_eq_left (mul_nonneg hδ.le (saw_nn h0 h1 _))
/-- outside the open box the partial derivatives vanish: `φ ≥ 0` has a minimum there or is not differentiable -/
theorem lamP_pd_zero (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) {x : V3_D} (h : ¬ ∀ i, lo i < x i ∧ x i < hi i) (i : Fin 3) : pd (lamP l δ ν lo hi) i x = 0 := by
  unfold pd
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => ?_)
  simp only [Function.update_eq_self]
  rw [lamP_zero h0 h1 hδ h]
  exact le_min (le_max_left _ _) (mul_nonneg hδ.le (saw_nn h0 h1 _))
theorem lamP_pd (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) {x : V3_D} (hx : ∀ i, δ ≤ x i - lo i ∧ δ ≤ hi i - x i) {σ : ℝ} (hs : HasDerivAt (saw l) σ (dot3_D ν x / δ)) (i : Fin 3) :
    pd (lamP l δ ν lo hi) i x = σ * ν i := by
  unfold pd
  have cu : Continuous fun t => Function.update x i t := continuous_const.update i continuous_id
  have lt : δ * saw l (dot3_D ν x / δ) < psi lo hi x := by have := saw_le h0 h1 (dot3_D ν x / δ); have := psi_ge hx; nlinarith
  have e : (fun t => lamP l δ ν lo hi (Function.update x i t)) =ᶠ[𝓝 (x i)] fun t => δ * saw l (dot3_D ν (Function.update x i t) / δ) := by
    have c1 : ContinuousAt (fun t => δ * saw l (dot3_D ν (Function.update x i t) / δ)) (x i) := (continuous_const.mul ((saw_cont h0 h1).comp (((dot_cont ν).comp cu).div_const δ))).continuousAt
    have c2 : ContinuousAt (fun t => psi lo hi (Function.update x i t)) (x i) := ((psi_cont lo hi).comp cu).continuousAt
    filter_upwards [c1.eventually_lt c2 (by simpa using lt)] with t ht using min_eq_right ht.le
  rw [e.deriv_eq]
  have e' : (fun t => δ * saw l (dot3_D ν (Function.update x i t) / δ)) = fun t => δ * saw l ((ν i * t + (dot3_D ν x - ν i * x i)) / δ) := by funext t; rw [dot_upd]
  rw [e']
  have k : HasDerivAt (fun t => (ν i * t + (dot3_D ν x - ν i * x i)) / δ) (ν i / δ) (x i) := by
    simpa using (((hasDerivAt_id (x i)).const_mul (ν i)).add_const (dot3_D ν x - ν i * x i)).div_const δ
  have v : (ν i * x i + (dot3_D ν x - ν i * x i)) / δ = dot3_D ν x / δ := by congr 1; ring
  have := (HasDerivAt.comp (x i) (by rw [v]; exact hs) k).const_mul δ
  rw [show σ * ν i = δ * (σ * (ν i / δ)) by field_simp]
  exact this.deriv

/-- `d × ν` -/
def crs (d ν : V3_D) : V3_D := ![d 1 * ν 2 - d 2 * ν 1, d 2 * ν 0 - d 0 * ν 2, d 0 * ν 1 - d 1 * ν 0]
/-- the correction -/
def lamV (l δ : ℝ) (ν lo hi d : V3_D) : V3_D → V3_D := crossF (lamP l δ ν lo hi) (crs d ν)
theorem lamV_val (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) {d : V3_D} (hν : V3_D.sq ν = 1) (hd : dot3_D ν d = 0) {x : V3_D} (hx : ∀ i, δ ≤ x i - lo i ∧ δ ≤ hi i - x i) {σ : ℝ}
    (hs : HasDerivAt (saw l) σ (dot3_D ν x / δ)) : lamV l δ ν lo hi d x = σ • d := by
  have p := lamP_pd (ν := ν) h0 h1 hδ hx hs
  unfold V3_D.sq at hν; unfold dot3_D at hd; simp only [Fin.sum_univ_three] at hν hd
  ext i; unfold lamV crossF crs; simp only [p]
  fin_cases i <;> simp
  · linear_combination σ * d 0 * hν - σ * ν 0 * hd
  · linear_combination σ * d 1 * hν - σ * ν 1 * hd
  · linear_combination σ * d 2 * hν - σ * ν 2 * hd
theorem lamV_zero (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) {d x : V3_D} (h : ¬ ∀ i, lo i < x i ∧ x i < hi i) : lamV l δ ν lo hi d x = 0 := by
  unfold lamV crossF; simp only [lamP_pd_zero h0 h1 hδ h]; ext i; fin_cases i <;> simp
theorem lamV_bd (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) (hν : ∀ i, |ν i| ≤ 1) {d : V3_D} {M : ℝ} (hd : ∀ i, |d i| ≤ M) (x : V3_D) (i : Fin 3) : |lamV l δ ν lo hi d x i| ≤ 4 * M := by
  have b := fun i => (lamP_nice (lo := lo) (hi := hi) h0 h1 hδ hν).bd i x
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hd 0)
  have two : ∀ {a b c e : ℝ} {r s : ℝ}, |a| ≤ r → |b| ≤ s → |c| ≤ r → |e| ≤ s → |a * b - c * e| ≤ 2 * (r * s) := fun {a b c e r s} h1 h2 h3 h4 => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have := mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)
    linarith
  have c : ∀ i, |crs d ν i| ≤ 2 * M := fun i => by
    unfold crs; fin_cases i <;> simp <;> exact (two (hd _) (hν _) (hd _) (hν _)).trans (by linarith)
  unfold lamV crossF
  fin_cases i <;> simp <;> exact (two (b _) (c _) (b _) (c _)).trans (by linarith)
theorem lamV_meas (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) (hν : ∀ i, |ν i| ≤ 1) (d : V3_D) : Measurable (lamV l δ ν lo hi d) := by
  have m := fun i => pd_meas (lamP_nice (lo := lo) (hi := hi) h0 h1 hδ hν).cont i
  refine measurable_pi_lambda _ fun i => ?_
  unfold lamV crossF
  fin_cases i <;> simp <;> exact ((m _).mul_const _).sub ((m _).mul_const _)
theorem lamV_WZ (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : 0 < δ) (hν : ∀ i, |ν i| ≤ 1) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, hi i ≤ 1) (d : V3_D) : WZ (lamV l δ ν lo hi d) :=
  crossF_WZ (lamP_nice h0 h1 hδ hν) (fun x hx => lamP_zero h0 h1 hδ fun h => hx ⟨fun i => (hlo i).trans (h i).1.le, fun i => (h i).2.le.trans (hhi i)⟩) _
/-- a unit vector orthogonal to `d` -/
theorem exists_orth (d : V3_D) : ∃ ν : V3_D, V3_D.sq ν = 1 ∧ dot3_D ν d = 0 ∧ ∀ i, |ν i| ≤ 1 := by
  have key : ∃ ν : V3_D, V3_D.sq ν = 1 ∧ dot3_D ν d = 0 := by
    by_cases h : d 0 = 0 ∧ d 1 = 0
    · exact ⟨![1, 0, 0], by simp [V3_D.sq, Fin.sum_univ_three], by simp [dot3_D, Fin.sum_univ_three, h.1]⟩
    · have p : 0 < d 0 ^ 2 + d 1 ^ 2 := by
        by_contra hn
        exact h ⟨by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)], by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]⟩
      set r := Real.sqrt (d 0 ^ 2 + d 1 ^ 2)
      have r0 : 0 < r := Real.sqrt_pos.2 p
      have r2 : r ^ 2 = d 0 ^ 2 + d 1 ^ 2 := Real.sq_sqrt p.le
      refine ⟨![d 1 / r, -(d 0 / r), 0], ?_, ?_⟩
      · simp only [V3_D.sq, Fin.sum_univ_three]; simp
        rw [div_pow, div_pow, ← add_div, r2, add_comm]; exact div_self p.ne'
      · simp only [dot3_D, Fin.sum_univ_three]; simp; ring
  obtain ⟨ν, a, b⟩ := key
  refine ⟨ν, a, b, fun i => ?_⟩
  rw [← sq_le_one_iff_abs_le_one, ← a]
  exact Finset.single_le_sum (f := fun i => ν i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
#print axioms lamV_WZ
#print axioms lamV_val
end FH.K
