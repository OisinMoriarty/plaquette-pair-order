/-
FH.R7_D4c: **Theorem D.4 (l. 3139), (D6)**: `kernel_ge`, for every admitted record with the cap order, every `H ≠ 0` (`∞` included), every field `|b_i| ≤ 1` and every potential `≥ -3 vol`, with the absolute constant `300`.
The leading term `201 s^{3+7σ}` comes from `O(s)` moves for each of at most `s^{2+3σ}` prescribed actions, in gaps of length at least `exp(-s^{4σ})` on average (tests 2, 3, 4). No axioms, no `sorry`.
-/
import FH.R7_D4b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH FH.Fin

theorem logZ_ge {Y : ℝ} {z : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp (-Y)) ≤ z) : ((-Y : ℝ) : EReal) ≤ logZ z := by
  have h0 : z ≠ 0 := fun h' => by rw [h', nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h; exact absurd h (not_le.2 (Real.exp_pos _))
  unfold logZ; rw [if_neg h0]
  split
  · exact le_top
  · next ht =>
    refine EReal.coe_le_coe_iff.2 ?_
    have : Real.exp (-Y) ≤ z.toReal := (ENNReal.ofReal_le_iff_le_toReal ht).1 h
    rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le this)]; exact this
/-- with the cost of `m` pins -/
theorem logZ_pin {Y : ℝ} {z Ha : ℝ≥0∞} {m : ℕ} (hm : Ha = ⊤ → m = 0) (h : ENNReal.ofReal (gOf Ha ^ m * Real.exp (-Y)) ≤ z) : ((-Y : ℝ) : EReal) ≤ logZ z + ((Ha * (m : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
  by_cases ht : Ha = ⊤
  · rw [hm ht] at h ⊢
    rw [pow_zero, one_mul] at h
    simpa using logZ_ge h
  · have e : gOf Ha ^ m * Real.exp (-Y) = Real.exp (-(Y + Ha.toReal * m)) := by
      unfold gOf; rw [if_neg ht, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [e] at h
    have k := logZ_ge h
    have e2 : Ha * (m : ℝ≥0∞) = ENNReal.ofReal (Ha.toReal * m) := by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht, ENNReal.ofReal_natCast]
    have e3 : ((Ha * (m : ℝ≥0∞) : ℝ≥0∞) : EReal) = ((Ha.toReal * m : ℝ) : EReal) := by
      rw [e2, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [e3]
    calc ((-Y : ℝ) : EReal) = ((-(Y + Ha.toReal * m) : ℝ) : EReal) + ((Ha.toReal * m : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ ≤ _ := add_le_add k le_rfl
theorem gOf_mem (H : ℝ≥0∞) : 0 ≤ gOf H ∧ gOf H ≤ 1 := by
  unfold gOf; split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)⟩

/-- how large the side must be; `τ, σ` are fixed before -/
structure Lg (τ σ s : ℝ) : Prop where
  s3 : 30000 ≤ s
  a : 40000 + 8 * τ ≤ s ^ σ
  U : Real.log (max 1 (2 / τ)) + Real.log (3001 * s ^ 3) ≤ s ^ σ
theorem lg_ev (τ : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∃ s₀, ∀ s, s₀ ≤ s → Lg τ σ s := by
  have h1 := tendsto_rpow_atTop hσ
  have h2 : ∀ᶠ s : ℝ in atTop, Real.log s ≤ 1 / 6 * s ^ σ := by
    have := (isLittleO_log_rpow_atTop hσ).def (show (0 : ℝ) < 1 / 6 by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with s hs h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by positivity)] at hs; exact hs
  obtain ⟨s₀, h⟩ := eventually_atTop.1 ((eventually_ge_atTop (30000 : ℝ)).and ((h1.eventually_ge_atTop (40000 + 8 * τ)).and (h2.and (h1.eventually_ge_atTop (2 * (Real.log (max 1 (2 / τ)) + Real.log 3001))))))
  refine ⟨s₀, fun s hs => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h s hs
  refine ⟨a1, a2, ?_⟩
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; linarith

/-- the arithmetic: `a = s^σ` -/
theorem arith {τ s a L n K F G V : ℝ} (hτ : 0 < τ) (hs : 30000 ≤ s) (ha : 40000 + 8 * τ ≤ a) (hL0 : 0 ≤ L) (hL : L ≤ s + 128) (hn0 : 0 ≤ n) (hn : n ≤ s ^ 2 * a ^ 3) (hK : K = 200 * L + 20) (hF0 : 0 ≤ F) (hF : F ≤ 3000 * s ^ 3)
    (hG : G ≤ s ^ 2 * a + n * (a + a ^ 4)) (hV0 : 0 ≤ V) (hV : V ≤ 4 * s ^ 3) {m v : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1) (hv : v ≤ 5 / 4) :
    2 * (F * (a + a ^ 4)) + K * G + (τ * m * (2 * V) + 1 * (4 * (K * n + 2 * F) + (2 + v) * V) + 3 * V) ≤ 270 * (s ^ 3 * a ^ 7) := by
  have a1 : 1 ≤ a := by linarith
  have a0 : 0 ≤ a := by linarith
  have s0 : 0 ≤ s := by linarith
  have K1 : K ≤ 201 * s := by linarith
  have K0 : 0 ≤ K := by linarith
  have p1 : a ≤ a ^ 4 := by nlinarith [one_le_pow₀ a1 (n := 3), pow_succ a 3]
  have p3 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ a1 (by norm_num)
  have p4 : 1 ≤ a ^ 4 := one_le_pow₀ a1
  have S : 0 ≤ s ^ 3 := by positivity
  have t1 : F * (a + a ^ 4) ≤ (3000 * s ^ 3) * (2 * a ^ 4) := mul_le_mul hF (by linarith) (by positivity) (by positivity)
  have G1 : G ≤ s ^ 2 * a ^ 4 + s ^ 2 * a ^ 3 * (a + a ^ 4) := hG.trans (add_le_add (mul_le_mul_of_nonneg_left p1 (by positivity)) (mul_le_mul_of_nonneg_right hn (by positivity)))
  have t2 : K * G ≤ 201 * s * (s ^ 2 * a ^ 4 + s ^ 2 * a ^ 3 * (a + a ^ 4)) := (mul_le_mul_of_nonneg_left G1 K0).trans (mul_le_mul_of_nonneg_right K1 (by positivity))
  have t3 : τ * m * (2 * V) ≤ τ * 1 * (2 * (4 * s ^ 3)) := by gcongr
  have t4 : K * n ≤ 201 * s * (s ^ 2 * a ^ 3) := mul_le_mul K1 hn hn0 (by positivity)
  have t5 : (2 + v) * V ≤ (13 / 4) * (4 * s ^ 3) := (mul_le_mul_of_nonneg_right (by linarith) hV0).trans (mul_le_mul_of_nonneg_left hV (by norm_num))
  have e1 : 201 * s * (s ^ 2 * a ^ 4 + s ^ 2 * a ^ 3 * (a + a ^ 4)) = 402 * (s ^ 3 * a ^ 4) + 201 * (s ^ 3 * a ^ 7) := by ring
  have e2 : 201 * s * (s ^ 2 * a ^ 3) = 201 * (s ^ 3 * a ^ 3) := by ring
  have q3 : s ^ 3 * a ^ 3 ≤ s ^ 3 * a ^ 4 := mul_le_mul_of_nonneg_left p3 S
  have q0 : s ^ 3 ≤ s ^ 3 * a ^ 4 := le_mul_of_one_le_right S p4
  have q00 : τ * s ^ 3 ≤ τ * (s ^ 3 * a ^ 4) := mul_le_mul_of_nonneg_left q0 hτ.le
  have big : (40000 + 8 * τ) * (s ^ 3 * a ^ 4) ≤ s ^ 3 * a ^ 7 := by
    have : 40000 + 8 * τ ≤ a ^ 3 := ha.trans (by nlinarith [mul_le_mul a1 a1 zero_le_one a0, pow_succ a 2])
    calc _ ≤ a ^ 3 * (s ^ 3 * a ^ 4) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have pos : 0 ≤ s ^ 3 * a ^ 4 := by positivity
  nlinarith

theorem FF_le {L : ℕ} {s : ℝ} (hs : 30000 ≤ s) (hL : (L : ℝ) ≤ s + 128) : (FF (L * L) (2 * L) : ℝ) ≤ 3000 * s ^ 3 := by
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have s0 : 0 ≤ s := by linarith
  have L2 : (L : ℝ) ≤ 2 * s := by linarith
  have e : (FF (L * L) (2 * L) : ℝ) = (L : ℝ) * L * (288 * L + 27) + 280 * L + 30 := by unfold FF; push_cast; ring
  rw [e]
  have k1 : (L : ℝ) * L * (288 * L + 27) ≤ (2 * s) * (2 * s) * (577 * s) := mul_le_mul (mul_le_mul L2 L2 L0 (by positivity)) (by linarith) (by positivity) (by positivity)
  have k2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ (by linarith)
  have k3 : s * 1 ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left k2 s0
  have e2 : (2 * s) * (2 * s) * (577 * s) = 2308 * s ^ 3 := by ring
  have e3 : s * s ^ 2 = s ^ 3 := by ring
  have s3 : s ≤ s ^ 3 := by linarith
  rw [e2] at k1
  have : 280 * (L : ℝ) + 30 ≤ 561 * s := by linarith
  have k4 : (30 : ℝ) ≤ s := by linarith
  linarith [k1, this, s3]
theorem card_ge {L : ℕ} {s h : ℝ} (hs : 30000 ≤ s) (hL : s - 128 ≤ L) (hh : h ≤ 1 / 400) : 40 * (h * s ^ 2) + 32 ≤ (L : ℝ) ^ 2 := by
  have x1 : h * s ^ 2 ≤ 1 / 400 * s ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have x2 : (s - 128) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  nlinarith
theorem vol_le {L s : ℝ} (hs : 30000 ≤ s) (L0 : 0 ≤ L) (hL : L ≤ s + 128) : L ^ 2 ≤ 4 * s ^ 2 ∧ L ^ 2 * s ≤ 4 * s ^ 3 := by
  have h : L ^ 2 ≤ 4 * s ^ 2 := by
    calc L ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ L0 (by linarith) 2
      _ = _ := by ring
  refine ⟨h, ?_⟩
  calc _ ≤ 4 * s ^ 2 * s := mul_le_mul_of_nonneg_right h (by linarith)
    _ = _ := by ring
section main
variable {P : Params} {Q : Box} {lam : Record} {H : ℝ≥0∞}
theorem amp_01 (hs : 1 ≤ Q.s) (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) : TT P H Q.s ≤ Q.s ^ 3 := by
  have s0 : 0 ≤ Q.s := by linarith
  have h1 : amp P H Q.s ≤ 1 := max_le (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)) ((min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)))
  have h0 : 0 ≤ amp P H Q.s := (Real.rpow_nonneg s0 _).trans (le_max_left _ _)
  unfold TT
  calc _ ≤ 1 ^ 2 * Q.s ^ 3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = _ := by ring

/-- what is used of the parameters -/
structure Pok (P : Params) : Prop where
  σ : 0 < P.σ
  γ : 0 ≤ P.γ
  θ : 0 ≤ P.θ₁
  ζ : P.ζ ≤ 1
  ξ : P.ξ₁ ≤ 1 + 4 * P.σ
  μ : |P.μ| ≤ 1
  ν : |P.ν - 1| ≤ 1 / 4
  h : P.h₀ ≤ 1 / 400

set_option maxHeartbeats 1000000 in
/-- **Theorem D.4** for a potential that is bounded below, constant `300` -/
theorem kernel_ge (hP : Pok P) (hL : Lg P.τ P.σ Q.s) (hQ : Q.IsCube) {Ha : ℝ≥0∞} (hHa : Ha ≤ H) (hT : Ha = ⊤ → H = ⊤) {b : Fin 3 → ℝ} (hb : ∀ i, |b i| ≤ 1) (had : Admitted P H Q lam) {Φ : History → ℝ} (hΦ : ∀ h, -(3 * Q.vol) ≤ Φ h) :
    ((-(300 * Q.s ^ (3 + 7 * P.σ)) : ℝ) : EReal) ≤ logZ (kernel P (gOf Ha) b Φ Q lam.wlo lam.whi lam.timed) + ((Ha * ((netCount Q lam).natAbs : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
  classical
  obtain ⟨hw, hadd, h1, h2, h3, h4, h5⟩ := had
  obtain ⟨lat, hLL, hLs, hlen⟩ := hQ
  set s := Q.s with hsdef
  have s1 := hL.s3
  have s0 : 0 < s := by linarith
  set a := s ^ P.σ with hadef
  have a40 := hL.a
  have τ0 := P.hτ
  have a1 : 1 ≤ a := by linarith
  have a0 : 0 < a := by linarith
  have pw : ∀ k : ℕ, s ^ ((k : ℝ) * P.σ) = a ^ k := fun k => by rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul s0.le]; congr 1; ring
  have e7 : s ^ (3 + 7 * P.σ) = s ^ 3 * a ^ 7 := by rw [Real.rpow_add s0, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, pw 7]; norm_num
  have e4 : s ^ (4 * P.σ) = a ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, pw 4]
  have e23 : s ^ (2 + 3 * P.σ) = s ^ 2 * a ^ 3 := by rw [Real.rpow_add s0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, pw 3]; norm_num
  -- the lattice sides
  have hL1 : Q.L2 = Q.L1 := hLL.symm
  have L12 := abs_le.1 hLs
  have b2 : ((b₀ : ℕ) : ℝ) / 2 = 128 := by norm_num [b₀]
  rw [b2] at L12
  have Lge : s - 128 ≤ Q.L1 := by linarith [L12.1]
  have Lle : (Q.L1 : ℝ) ≤ s + 128 := by linarith [L12.2]
  have L2 : 6 ≤ Q.L1 := by have : (6 : ℝ) ≤ Q.L1 := by linarith
                           exact_mod_cast this
  have hR : Rect Q.sites (2 * Q.L1) := ⟨Q.x1, Q.x2, Q.L1, Q.L2, by omega, by omega, by omega, rfl⟩
  have cardN : Q.sites.card = Q.L1 * Q.L1 := by unfold Box.sites; rw [Finset.card_product, Int.card_Ico, Int.card_Ico, hL1]; simp
  have cardR : (Q.sites.card : ℝ) = (Q.L1 : ℝ) ^ 2 := by rw [cardN]; push_cast; ring
  have M6 : 6 ≤ Q.sites.card := by rw [cardN]; nlinarith
  have vol : Q.vol = (Q.L1 : ℝ) ^ 2 * s := by unfold Box.vol; rw [hL1, hlen]; ring
  have L0 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  obtain ⟨Lsq, Lcu⟩ := vol_le s1 L0 Lle
  have V0 : 0 ≤ Q.vol := by rw [vol]; positivity
  have V4 : Q.vol ≤ 4 * s ^ 3 := by rw [vol]; exact Lcu
  -- the actions
  set as := (srt lam.acts).map tu with has
  have clk := clock_eq hadd
  have nod : (lam.acts.map (·.t)).Nodup := by rw [← clk]; exact h3.1.1
  have so : as.Pairwise fun a b => a.1 < b.1 := by rw [has, List.pairwise_map]; exact srt_lt nod
  have mem : ∀ q ∈ as, ∃ x ∈ lam.acts, q = tu x := fun q hq => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq; exact ⟨x, (srt_perm _).subset hx, rfl⟩
  have hx : ∀ q ∈ as, q.2.x ∈ Q.sites := fun q hq => by obtain ⟨x, hx, rfl⟩ := mem q hq; exact (hw x hx).1
  have hp : lam.timed.Perm (as.map tm) := by
    rw [has, List.map_map]; exact (srt_perm lam.acts).symm.map _
  have nlen : as.length = lam.acts.length := by rw [has, List.length_map]; exact (srt_perm _).length_eq
  have n2 : (as.length : ℝ) ≤ s ^ 2 * a ^ 3 := by
    have := h2; unfold test2 at this
    have k := sum_KP lat hw hadd (lastLevel P.B Q.s)
    have k' : (∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T) = as.length := by rw [nlen]; exact_mod_cast k
    rw [k'] at this
    simpa [tol₀, e23, ← hsdef] using this
  -- distance from the ends
  set q := qAp P s with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg s0.le _))
  have lq : Real.log (1 / q) = a ^ 4 := by rw [hq, qAp, one_div, Real.log_inv, Real.log_exp, neg_neg, e4]
  have ht : ∀ x ∈ as, q ≤ x.1 - Q.t0 ∧ q ≤ Q.t1 - x.1 := fun x hx' => by
    obtain ⟨y, hy, rfl⟩ := mem x hx'
    have cl : y.t ∈ lam.clock := by rw [clk]; exact List.mem_map_of_mem hy
    obtain ⟨-, t0, t1, -⟩ := hw y hy
    have k0 := h3.2 _ cl 0 (Nat.zero_le _)
    have k1 := h3.2 _ cl _ le_rfl
    have p0 : tplane Q (lastLevel P.B Q.s) 0 = Q.t0 := by simp [tplane]
    have p1 : tplane Q (lastLevel P.B Q.s) (2 ^ lastLevel P.B Q.s) = Q.t1 := by
      unfold tplane Box.t1; push_cast; rw [mul_div_assoc, div_self (by positivity), mul_one]
    rw [p0, abs_of_pos (by linarith)] at k0
    rw [p1, abs_of_neg (by linarith)] at k1
    exact ⟨k0, by show q ≤ Q.t1 - y.t; linarith⟩
  -- the gaps
  have G : gsm (fun g => a + lam1 g) (as.map (·.1)) ≤ s ^ 2 * a + as.length * (a + a ^ 4) := by
    have st : as.map (·.1) = (lam.clock).mergeSort fun a b => decide (a ≤ b) := by
      rw [clk, ← srt_t, has, List.map_map]; rfl
    have k := gsm_le (f := fun g => a + lam1 g) (f' := fun g => logp (q / g)) (c := a + a ^ 4) (by positivity) (fun x hx => by
      have : lam1 x ≤ logp (q / x) + a ^ 4 := by
        unfold lam1 logp
        refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
        have : Real.log (1 / x) = Real.log (q / x) + a ^ 4 := by
          rw [← lq, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
        rw [this]; exact add_le_add (le_max_right _ _) le_rfl
      show a + lam1 x ≤ logp (q / x) + (a + a ^ 4); linarith) (l := as.map (·.1)) (by rw [List.pairwise_map]; exact so)
    rw [List.length_map] at k
    refine k.trans (add_le_add ?_ le_rfl)
    rw [st, ← gsm_gaps]
    unfold test4 at h4
    refine h4.trans ?_
    simp only [tol₀, one_mul]
    split
    · rw [← hsdef, Real.rpow_add s0, Real.rpow_two]
    · have := amp_01 (P := P) (Q := Q) (H := H) (by linarith) hP.γ hP.θ
      rw [div_le_iff₀ s0]
      calc a * TT P H s ≤ a * s ^ 3 := mul_le_mul_of_nonneg_left this a0.le
        _ = _ := by ring
  -- sizes
  set K := KK (2 * Q.L1) with hK
  set F := FF Q.sites.card (2 * Q.L1) with hF
  have KR : (K : ℝ) = 200 * (Q.L1 : ℝ) + 20 := by rw [hK]; unfold KK; push_cast; ring
  have FR : (F : ℝ) ≤ 3000 * s ^ 3 := by rw [hF, cardN]; exact FF_le s1 Lle
  have U1 : Real.log (max 1 (2 / P.τ)) + Real.log (F + 1) ≤ a := by
    refine le_trans (add_le_add le_rfl (Real.log_le_log (by positivity) ?_)) hL.U
    have : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have νb := abs_le.1 hP.ν
  have νa : |P.ν| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [νb.1, νb.2]
  have X := arith (m := |P.μ|) (v := |P.ν|) τ0 s1 a40 L0 Lle (Nat.cast_nonneg as.length) n2 KR (Nat.cast_nonneg F) FR G V0 V4 (abs_nonneg _) hP.μ νa
  obtain ⟨g0, g1⟩ := gOf_mem Ha
  have hsp : sp as = (lam.acts.map fun a => a.u.dpar).sum := by unfold sp; rw [has, List.map_map]; exact ((srt_perm lam.acts).map _).sum_eq
  have hsn : sn as = sumDn lam.acts := by rw [has, sn_tu]; exact sumDn_perm (srt_perm _)
  have par : parity Q.sites lam.wlo + sp as = parity Q.sites lam.whi := by
    have := h1.2.2.1; unfold netParity at this; rw [hsp]; linear_combination -this
  -- the bound for `np` pins
  have main : ∀ np, Goal Q.sites (2 * Q.L1) lam.wlo lam.whi as np → ENNReal.ofReal (gOf Ha ^ np * Real.exp (-(270 * (s ^ 3 * a ^ 7)))) ≤ kernel P (gOf Ha) b Φ Q lam.wlo lam.whi lam.timed := fun np ⟨W, hW, e⟩ => by
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg g0 _))) (low P g0 g1 hb hΦ Q rfl KF hp e so q0 q1 ht (by rw [hlen]; linarith) U1 hW)
    rw [lq]; unfold Xp; push_cast
    linarith
  by_cases hscr : Screened P H s
  · -- screened side
    have M4 : (Q.sites.card : ℝ) ≤ 4 * s ^ 2 := by rw [cardR]; exact Lsq
    have k := main _ (goalP hR M6 as hx par)
    have Hf : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hscr
    have Haf : Ha ≠ ⊤ := fun h => Hf (hT h)
    have hh : Ha.toReal ≤ s * a ^ 4 := by
      have : Ha.toReal ≤ s ^ P.ξ₁ := ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg s0.le _) (hHa.trans hscr)
      refine this.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hP.ξ).trans ?_)
      rw [Real.rpow_add s0, Real.rpow_one, e4]
    set np := 4 * as.length + 4 * Q.sites.card + 2 with hnp
    have npR : (np : ℝ) ≤ 21 * (s ^ 2 * a ^ 3) := by
      rw [hnp]; push_cast
      have x1 : 1 ≤ a ^ 3 := one_le_pow₀ a1
      have x2 : s ^ 2 ≤ s ^ 2 * a ^ 3 := le_mul_of_one_le_right (by positivity) x1
      have x3 : 2 ≤ s ^ 2 := by nlinarith
      linarith
    have e : gOf Ha ^ np * Real.exp (-(270 * (s ^ 3 * a ^ 7))) = Real.exp (-(270 * (s ^ 3 * a ^ 7) + Ha.toReal * np)) := by
      unfold gOf; rw [if_neg Haf, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [e] at k
    refine le_trans ?_ (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    refine le_trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_)) (logZ_ge k)
    have : Ha.toReal * np ≤ (s * a ^ 4) * (21 * (s ^ 2 * a ^ 3)) := mul_le_mul hh npR (Nat.cast_nonneg _) (by positivity)
    have e' : (s * a ^ 4) * (21 * (s ^ 2 * a ^ 3)) = 21 * (s ^ 3 * a ^ 7) := by ring
    have : 0 ≤ s ^ 3 * a ^ 7 := by positivity
    rw [e7]; linarith
  · -- regular side
    obtain ⟨-, h6, -⟩ := h5 hscr
    have nb : ∀ f : Face, ¬ Bad P P.h₀ Q lam ⟨f, 0, 0, 0⟩ := fun f hb => by
      have := h6.1 _ (top_all P.B f) hb
      have w : (⟨f, 0, 0, 0⟩ : Tile).width Q = s := by simp [Tile.width, hsdef]
      rw [w] at this
      have : s ^ P.ζ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hP.ζ
      rw [Real.rpow_one] at this; linarith
    obtain ⟨c1, c2, m1, m2, c3⟩ := count_ok hw hadd h3.1.2 nb
    have D : 40 * (P.h₀ * Q.s ^ 2) + 32 ≤ (Q.sites.card : ℝ) := by
      rw [cardR]; exact card_ge s1 Lge hP.h
    have tot : sumDn lam.acts = sumDn (lam.acts.filter fun a => decide (a.t < Q.t1)) := by
      rw [List.filter_eq_self.2 fun x hx => by simpa using (hw x hx).2.2.1]
    have g := goalN hR as hx hP.ν D c1 c2 m1 m2 (fun i hi => by
      obtain ⟨θ, e⟩ := sn_take nod (i := i) hi
      rw [e]; exact c3 θ) (by rw [hsn, tot]; exact c3 _) par
    have e : count Q.sites lam.whi - count Q.sites lam.wlo - sn as = netCount Q lam := by rw [hsn]; rfl
    rw [e] at g
    refine le_trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_)) (logZ_pin (fun h => by rw [h1.2.2.2 (hT h)]; rfl) (main _ g))
    have : 0 ≤ s ^ 3 * a ^ 7 := by positivity
    rw [e7]; linarith
end main
#print axioms kernel_ge
end FH.R7
