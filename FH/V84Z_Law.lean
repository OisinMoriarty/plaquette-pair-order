/-
V84Z_Law. The integrand of group A of H.13 (modules W13_*, W13L_*)'s `effJ` is literally e^W in the jet
algebra, with the bare part of W written out. Its contractions are the
fifteen partitions, offsets included, integrated against the law (H10).
-/
import FH.V84Z_Con
import FH.W13_Interface
import FH.C86P_Exact

open MeasureTheory
noncomputable section
namespace FH.V84Z
open Classical Function FH.W13 FH.W13.Slot FH.C86Z
variable {α : Type} [Fintype α]

/-! ## The logarithm of 1 + y in the truncated algebra -/

def logJ (y : Jet α) : Jet α :=
  y - Jet.base (1/2) * y^2 + Jet.base (1/3) * y^3 - Jet.base (1/4) * y^4

theorem pow_high {y : Jet α} (h : Jet.zeroProbe y = 0) {n : ℕ} (hn : 5 ≤ n) : y^n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, Jet.pow5 h, zero_mul]

theorem exp_log {y : Jet α} (h : Jet.zeroProbe y = 0) : expJ (logJ y) = 1 + y := by
  have hz : Jet.zeroProbe (logJ y) = 0 := by
    simp only [logJ, map_sub, map_add, map_mul, map_pow, h]; norm_num
  have ht : tailJ (logJ y) = logJ y := by
    unfold tailJ
    rw [hz]
    have : (Jet.base 0 : Jet α) = 0 := map_zero Jet.scalar
    rw [this, sub_zero]
  have b (c : ℂ) : (Jet.base c : Jet α) = Jet.scalar c := rfl
  have num (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Jet α) = Jet.scalar (OfNat.ofNat n : ℂ) :=
    (map_ofNat Jet.scalar n).symm
  have hc : (Jet.base 24 : Jet α) * (expJ (logJ y) - (1 + y)) = 0 := by
    have e : (Jet.base 24 : Jet α) * expJ (logJ y) =
        24 + 24 * logJ y + 12 * (logJ y)^2 + 4 * (logJ y)^3 + (logJ y)^4 := by
      unfold expJ e4
      rw [hz, ht, Complex.exp_zero, show (Jet.base 1 : Jet α) = 1 from rfl, one_mul]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, zero_add, pow_zero,
        mul_one, pow_one, mul_add, ← mul_assoc, ← Jet.base_product]
      norm_num
      simp only [b, map_one, map_ofNat]
      try ring
    have t2 : (12 : Jet α) * logJ y = 12 * y - 6 * y^2 + 4 * y^3 - 3 * y^4 := by
      unfold logJ
      have h6 : (12 : Jet α) * Jet.base (1/2) = 6 := by
        rw [num 12, num 6, b, ← map_mul]; norm_num
      have h4 : (12 : Jet α) * Jet.base (1/3) = 4 := by
        rw [num 12, num 4, b, ← map_mul]; norm_num
      have h3 : (12 : Jet α) * Jet.base (1/4) = 3 := by
        rw [num 12, num 3, b, ← map_mul]; norm_num
      linear_combination (-y^2) * h6 + y^3 * h4 - y^4 * h3
    -- clear all denominators
    have h5 := pow_high h (n := 5) le_rfl
    have k : (Jet.base (12^4) : Jet α) * ((Jet.base 24 : Jet α) * (expJ (logJ y) - (1+y))) = 0 := by
      have e12 : (Jet.base (12^4) : Jet α) = 12^4 := by rw [b, map_pow, map_ofNat]
      have e24 : (Jet.base 24 : Jet α) = 24 := by rw [b, map_ofNat]
      rw [mul_sub, e, e12, e24]
      have : (12:Jet α)^4 * (24 + 24 * logJ y + 12 * (logJ y)^2 + 4 * (logJ y)^3 + (logJ y)^4 -
          24 * (1+y)) = 12^4 * 24 + 12^3 * 24 * (12 * logJ y) + 12^3 * (12 * logJ y)^2 +
            12 * 4 * (12 * logJ y)^3 + (12 * logJ y)^4 - 12^4 * 24 * (1+y) := by ring
      rw [this, t2]
      ring_nf
      simp only [pow_high h (show 5 ≤ 5 by norm_num), pow_high h (show 5 ≤ 6 by norm_num),
        pow_high h (show 5 ≤ 7 by norm_num), pow_high h (show 5 ≤ 8 by norm_num),
        pow_high h (show 5 ≤ 9 by norm_num), pow_high h (show 5 ≤ 10 by norm_num),
        pow_high h (show 5 ≤ 11 by norm_num), pow_high h (show 5 ≤ 12 by norm_num),
        pow_high h (show 5 ≤ 13 by norm_num), pow_high h (show 5 ≤ 14 by norm_num),
        pow_high h (show 5 ≤ 15 by norm_num), pow_high h (show 5 ≤ 16 by norm_num), zero_mul,
        add_zero, sub_zero, neg_zero]
    have u : (Jet.base ((12^4:ℂ)⁻¹) : Jet α) * Jet.base (12^4) = 1 := by
      rw [← Jet.base_product]; norm_num; rfl
    calc _ = (Jet.base ((12^4:ℂ)⁻¹) : Jet α) * Jet.base (12^4) *
        ((Jet.base 24 : Jet α) * (expJ (logJ y) - (1+y))) := by rw [u, one_mul]
      _ = 0 := by rw [mul_assoc, k, mul_zero]
  have u : (Jet.base ((24:ℂ)⁻¹) : Jet α) * Jet.base 24 = 1 := by
    rw [← Jet.base_product]; norm_num; rfl
  refine sub_eq_zero.mp ?_
  calc _ = (Jet.base ((24:ℂ)⁻¹) : Jet α) * Jet.base 24 * (expJ (logJ y) - (1+y)) := by
        rw [u, one_mul]
    _ = 0 := by rw [mul_assoc, hc, mul_zero]

theorem exp_sum {ι : Type*} (s : Finset ι) (A : ι → Jet α) :
    expJ (∑ i ∈ s, A i) = ∏ i ∈ s, expJ (A i) := by
  have e0 : expJ (0 : Jet α) = 1 := by
    have := exp_log (α := α) (y := 0) (map_zero _)
    have hl : logJ (0 : Jet α) = 0 := by unfold logJ; ring
    rwa [hl, add_zero] at this
  induction s using Finset.induction_on with
  | empty => simp [e0]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expJ_add, ih]

/-! ## Contractions of the bare part -/

theorem probe_linear (p : α → ℂ) (i : Fin 4) (f : α → ℂ) :
    probe p i (linear f) = Jet.base (∑ a, p a * f a) := by
  ext u
  by_cases hi : u i = none
  · simp only [probe, if_pos hi, linear_leg f u i hi, Jet.base_cf]
    by_cases hu : u = vacant <;> simp [hu]
  · have hu : u ≠ vacant := by rintro rfl; exact hi rfl
    simp [probe, hi, hu]

/-- first contraction of one event -/
def one (p : α → ℂ) (g : α → ℂ) : ℂ := ∑ a, p a * g a

theorem probe_base (p : α → ℂ) (i : Fin 4) (c : ℂ) : probe p i (Jet.base c : Jet α) = 0 := by
  rw [probe_hit]; simp

/-- the two-slot value of the bare logarithm: a single event gives MINUS the
product, so that factors 1 + i u a give + u² . -/
theorem log_two (p q : α → ℂ) {i j : Fin 4} (h : i ≠ j) (g : α → ℂ) :
    Jet.zeroProbe (probe p i (probe q j (logJ (linear g)))) = -(one p g * one q g) := by
  have z (c : ℂ) : Jet.zeroProbe (Jet.base c : Jet α) = c := Jet.zeroProbe_base c
  have n2 : ∀ y : Jet α, logJ y = y + Jet.base (-(1/2)) * (y*y) + Jet.base (1/3) * (y*(y*y)) +
      Jet.base (-(1/4)) * (y*(y*(y*y))) := by
    intro y
    have m (c : ℂ) : (Jet.base (-c) : Jet α) = - Jet.base c := map_neg Jet.scalar c
    rw [m, m]; unfold logJ; ring
  rw [n2]
  simp only [probe_add, probe_mul, probe_base, probe_linear, map_add, map_mul, blank_base,
    zero_blank, z, probe_blank _ h, zero_linear, zero_mul, mul_zero, add_zero, zero_add, one]
  ring

theorem log_one (p : α → ℂ) (i : Fin 4) (g : α → ℂ) :
    Jet.zeroProbe (probe p i (logJ (linear g))) = one p g := by
  have z (c : ℂ) : Jet.zeroProbe (Jet.base c : Jet α) = c := Jet.zeroProbe_base c
  have n2 : ∀ y : Jet α, logJ y = y + Jet.base (-(1/2)) * (y*y) + Jet.base (1/3) * (y*(y*y)) +
      Jet.base (-(1/4)) * (y*(y*(y*y))) := by
    intro y
    have m (c : ℂ) : (Jet.base (-c) : Jet α) = - Jet.base c := map_neg Jet.scalar c
    rw [m, m]; unfold logJ; ring
  rw [n2]
  simp only [probe_add, probe_mul, probe_base, probe_linear, map_add, map_mul, blank_base,
    zero_blank, z, zero_linear, zero_mul, mul_zero, add_zero, one]

theorem probe_comm (p q : α → ℂ) {i j : Fin 4} (h : i ≠ j) (A : Jet α) :
    probe p i (probe q j A) = probe q j (probe p i A) := by
  ext u
  by_cases hi : u i = none <;> by_cases hj : u j = none
  · simp only [probe, hi, hj, if_true, update_of_ne h, update_of_ne h.symm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [update_comm h]; ring
  · simp [probe, hi, hj, update_of_ne h.symm]
  · simp [probe, hi, hj, update_of_ne h]
  · simp [probe, hi, hj]

/-- A slot that does not see the event gives zero before any other slot. -/
theorem log_off (p : α → ℂ) (i : Fin 4) {g : α → ℂ} (h : one p g = 0) :
    probe p i (logJ (linear g)) = 0 := by
  have hl : probe p i (linear g) = 0 := by
    rw [probe_linear]
    change (Jet.base (one p g) : Jet α) = 0
    rw [h]; exact map_zero Jet.scalar
  have n2 : ∀ y : Jet α, logJ y = y + Jet.base (-(1/2)) * (y*y) + Jet.base (1/3) * (y*(y*y)) +
      Jet.base (-(1/4)) * (y*(y*(y*y))) := by
    intro y
    have m (c : ℂ) : (Jet.base (-c) : Jet α) = - Jet.base c := map_neg Jet.scalar c
    rw [m, m]; unfold logJ; ring
  rw [n2]
  simp only [probe_add, probe_mul, probe_base, hl, zero_mul, mul_zero, add_zero]

theorem probe_zero (p : α → ℂ) (i : Fin 4) : probe p i (0 : Jet α) = 0 := by
  ext u; simp [probe]

theorem probe_sum {ι : Type*} (p : α → ℂ) (i : Fin 4) (s : Finset ι) (A : ι → Jet α) :
    probe p i (∑ k ∈ s, A k) = ∑ k ∈ s, probe p i (A k) := by
  induction s using Finset.induction_on with
  | empty => simp [probe_zero]
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, probe_add, ih]

theorem probes_add (p : Fin 4 → α → ℂ) (A B : Jet α) (s : List (Fin 4)) :
    probes p (A + B) s = probes p A s + probes p B s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [probes, ih, probe_add]; rfl

theorem probes_sum {ι : Type*} (p : Fin 4 → α → ℂ) (t : Finset ι) (A : ι → Jet α)
    (s : List (Fin 4)) : probes p (∑ k ∈ t, A k) s = ∑ k ∈ t, probes p (A k) s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [probes, ih, probe_sum]; rfl

theorem blk_add (p : Fin 4 → α → ℂ) (A B : Jet α) (S : Finset (Fin 4)) :
    blk p (A + B) S = blk p A S + blk p B S := by
  unfold blk; rw [probes_add, map_add]

theorem blk_sum {ι : Type*} (p : Fin 4 → α → ℂ) (t : Finset ι) (A : ι → Jet α)
    (S : Finset (Fin 4)) : blk p (∑ k ∈ t, A k) S = ∑ k ∈ t, blk p (A k) S := by
  unfold blk; rw [probes_sum, map_sum]

/-! ## Integration -/

/-- Contraction and integral commute; only integrability of the
coefficients is used. -/
theorem con_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : Ω → Jet α} (h : IntJ μ F)
    (p : Fin 4 → α → ℂ) (o : Fin 4 → ℂ) :
    con p o (intJ μ F) = ∫ ω, con p o (F ω) ∂μ ∧ Integrable (fun ω => con p o (F ω)) μ := by
  simp only [con_eq]
  constructor
  · rw [integral_finset_sum _ fun u _ => (h u).const_mul _]
    exact Finset.sum_congr rfl fun u _ => (integral_const_mul _ _).symm
  · exact integrable_finset_sum _ fun u _ => (h u).const_mul _

theorem path_exp {T X E ι : Type} [Fintype T] [Fintype X] [Fintype E] [Fintype ι]
    (f : T → X → ℂ) (g : ι → E → ℂ) :
    pathJ 1 f (fun _ => 1) g 0 =
      expJ (linear (exposure f) + ∑ i, logJ (linear (eventOnly (g i)))) := by
  have h1 : (Jet.base 1 : Jet (Coord T X E)) = 1 := map_one Jet.scalar
  have hw : C86Z.weight (exposure f) (0 : Coord T X E → ℂ) = expJ (linear (exposure f)) := by
    rw [C86Z.weight]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero]
    rw [h1, one_mul]
  have he : ∀ i, eventJ 1 (g i) (0 : Coord T X E → ℂ) = expJ (logJ (linear (eventOnly (g i)))) := by
    intro i
    rw [exp_log (zero_linear _), eventJ]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [h1]
  rw [expJ_add, exp_sum, pathJ, h1, one_mul, hw, Finset.prod_congr rfl fun i _ => he i]

/-! ## The actual integrand of `effJ` -/
section actual
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13.Interface

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (c : Cst) (R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

/-- the density read by the leg (t,x) -/
def dens (γ : HB d J) : T → Pl d → ℂ := fun t x => r.read t fun u => ((vl γ.1 x u).n : ℝ)

/-- the slope of the i-th event of the word; marks (absent in muB _ _ _ ∅
only through its support) have slope zero as in `wholeJ` -/
def slope (γ : HB d J) (i : Fin γ.1.1.1) : E → ℂ :=
  match γ.1.1.2.2 i with
  | .inl a => ρ (γ.1.2 i) (.inl a)
  | .inr _ => 0

/-- the bare part of W -/
def bareJ (γ : HB d J) : Jet (Coord T (Pl d) E) :=
  linear (exposure (dens d J r γ)) + ∑ i, logJ (linear (eventOnly (slope d J ρ γ i)))

omit [NeZero J] in
/-- **the bare factor is an exponential**, with no smallness assumption. -/
theorem whole_exp (γ : HB d J) : wholeJ d J r ρ γ = expJ (bareJ d J r ρ γ) :=
  path_exp (dens d J r γ) (slope d J ρ γ)

/-- W of (H10) as a jet -/
def WJ (N : ℕ) (γ : HB d J) : Jet (Coord T (Pl d) E) :=
  bareJ d J r ρ γ + (potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅

theorem effJ_exp (N : ℕ) : effJ b ε P hor d J c R₀ r ρ τ N =
    intJ (muB P J 0 ∅) fun γ => expJ (WJ b ε P hor d J c R₀ r ρ τ N γ) := by
  unfold effJ WJ
  simp only [whole_exp, expJ_add]

/-- NAMED. Integrability of the coefficients of the integrand of `effJ`. It
is not a clause of `Interface.Moments`, which stops at the trial formula. -/
def EffInt (N : ℕ) : Prop :=
  IntJ (muB P J 0 ∅) fun γ => expJ (WJ b ε P hor d J c R₀ r ρ τ N γ)

theorem zero_WJ (N : ℕ) (γ : HB d J) : Jet.zeroProbe (WJ b ε P hor d J c R₀ r ρ τ N γ) =
    (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ := by
  have hb : Jet.zeroProbe (bareJ d J r ρ γ) = 0 := by
    unfold bareJ
    rw [map_add, map_sum, zero_linear, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [logJ, map_sub, map_add, map_mul, map_pow, zero_linear]; norm_num
  unfold WJ
  rw [map_add, hb, zero_add]
  unfold PotJ.on
  rw [zero_sumJ]
  unfold Pot.on
  refine tsum_congr fun a => ?_
  unfold PotJ.read
  split
  · exact map_zero _
  · exact (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ ∅

/-- The scalar potential of the law is real. No hypothesis on the stages. -/
theorem scal_real (hD : D.Good) (h₂ : 2 ≤ d) (N : ℕ) (γ : HB d J) :
    ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).im = 0 := by
  have h := (FH.C86P.Cube.run_agrees c R₀ (FH.C86P.Physical.micro d J P hor 0)
    (FH.C86P.Physical.init b ε P hor d J c.κ h₂ 0) (FH.C86P.Physical.unit P hor d J)
    (FH.C86P.Physical.realStart b ε P hor d J c.κ hD) N).1.on Finset.univ γ ∅
  have h' : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ = ((_ : ℝ) : ℂ) := h.symm
  rw [h', Complex.ofReal_im]

/-- **The contracted fourth coefficient of `effJ`, unnormalized.** -/
theorem con_effJ (N : ℕ) (h : EffInt b ε P hor d J c R₀ r ρ τ N)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (o : Fin 4 → ℂ) :
    con p o (effJ b ε P hor d J c R₀ r ρ τ N) =
      ∫ γ, Complex.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅) *
        HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))) ∂muB P J 0 ∅ := by
  rw [effJ_exp, (con_int _ h p o).1]
  simp only [con_exp, zero_WJ]

/-- The same against the positive law of (H10), normalized by Z_per. -/
theorem con_law (hD : D.Good) (h₂ : 2 ≤ d) (N : ℕ) (h : EffInt b ε P hor d J c R₀ r ρ τ N)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (o : Fin 4 → ℂ) :
    con p o (effJ b ε P hor d J c R₀ r ρ τ N) / (Zeff b ε P hor d J c R₀ N : ℂ) =
      ∫ γ, HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))) ∂law b ε P hor d J c R₀ N ∧
    Integrable (fun γ => HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ))))
      (law b ε P hor d J c R₀ N) := by
  set Z := Zeff b ε P hor d J c R₀ N
  let w : HB d J → ℝ := fun γ => Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Z
  have wm : Measurable w := (Real.measurable_exp.comp hm).div_const _
  have w0 : ∀ γ, 0 ≤ w γ := fun γ => by positivity
  let F : HB d J → ℂ := fun γ => HY.p15 (off o (blk p (WJ b ε P hor d J c R₀ r ρ τ N γ)))
  have e (γ) : (w γ : ℂ) * F γ = con p o (expJ (WJ b ε P hor d J c R₀ r ρ τ N γ)) / (Z : ℂ) := by
    rw [con_exp, zero_WJ]
    have hr : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ =
        (((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re : ℂ) :=
      Complex.ext rfl (scal_real b ε P hor d J c R₀ hD h₂ N γ)
    conv_rhs => rw [hr]
    simp only [w, F]
    push_cast
    ring
  have hi := (con_int _ h p o).2.div_const (Z : ℂ)
  have hl : law b ε P hor d J c R₀ N = (muB P J 0 ∅).withDensity fun γ : HB d J => ((w γ).toNNReal : ENNReal) := rfl
  have wn : Measurable fun γ : HB d J => (w γ).toNNReal := wm.real_toNNReal
  have cast (γ) : ((w γ).toNNReal : ℝ) = w γ := Real.coe_toNNReal _ (w0 γ)
  constructor
  · rw [effJ_exp, (con_int _ h p o).1, hl, integral_withDensity_eq_integral_smul wn,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    change _ = ((w γ).toNNReal : ℝ) • F γ
    rw [cast, Complex.real_smul]
    exact (e γ).symm
  · rw [hl, integrable_withDensity_iff_integrable_smul wn]
    refine hi.congr (ae_of_all _ fun γ => ?_)
    change _ = ((w γ).toNNReal : ℝ) • F γ
    rw [cast, Complex.real_smul]
    exact (e γ).symm

end actual

end FH.V84Z
#print axioms FH.V84Z.exp_log
#print axioms FH.V84Z.log_two
#print axioms FH.V84Z.whole_exp
#print axioms FH.V84Z.con_effJ
#print axioms FH.V84Z.con_law
