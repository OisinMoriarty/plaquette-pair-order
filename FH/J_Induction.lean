/-
FH.J_Induction: Part J of the working text.md (lines 3930-4022), with F.0 (S-prior), D.0 (standing assumption),
G.3 (anchor, L₁, (G7)) and F.19, as an abstract induction. 

What is concrete here: sides are real numbers, torus sides are even natural numbers, constants depend on
`n` as in J.3, the hopping is a real number, slopes are included in the assertions (each assertion at a
side means: for every slope in the window (J1) of that side; the window shrinks with the side).
What is abstract: the assertions `Pre, Lo, P, F` (Theorem C.11, Lemma F.1, (F4), (F3)), the statements
`F19, G9, G10, H` at a torus or side, and the asymptotic statements `D17, D19, D20, G17, G20` along a sequence.
Every implication of Parts B-H is a field of `Inputs` with the hypotheses that the text gives it, at the
sides that the text names. Nothing in `Inputs` mentions an assertion at the side being proved, except
where the text does so.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology
noncomputable section
namespace FH.J

/-! ## Part 1. Elementary steps of J.2 and J.3, proved outright -/

/-- The infimum argument of Proposition J.2. `Bad` is a set of real sides, all at least `Df > 0`.
There is a bad side `D` such that no side `d ≤ (1-c)D` is bad. No smallest bad side is needed. -/
theorem exists_almost_minimal {Bad : Set ℝ} {Df c : ℝ} (hDf : 0 < Df) (hc0 : 0 < c) (hc1 : c < 1)
    (hB : ∀ D ∈ Bad, Df ≤ D) (hne : Bad.Nonempty) :
    ∃ D ∈ Bad, ∀ d, d ≤ (1 - c) * D → d ∉ Bad := by
  have hbdd : BddBelow Bad := ⟨Df, hB⟩
  have hI : Df ≤ sInf Bad := le_csInf hne hB
  have hI0 : 0 < sInf Bad := lt_of_lt_of_le hDf hI
  have h1c : 0 < 1 - c := by linarith
  have hlt : sInf Bad < sInf Bad / (1 - c) := by
    rw [lt_div_iff₀ h1c]; nlinarith
  obtain ⟨D, hD, hDl⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨D, hD, fun d hd hbad => ?_⟩
  have h1 : (1 - c) * D < sInf Bad := by
    rw [lt_div_iff₀ h1c] at hDl; linarith
  have h2 : sInf Bad ≤ d := csInf_le hbdd hbad
  linarith

/-- `J(D) = min{j : R_j > (log(2+D))^M}`, `R_j = R₀ϱ^j` (§0.6). -/
def Jof (R₀ ϱ M D : ℝ) : ℕ := sInf {j : ℕ | (Real.log (2 + D)) ^ M < R₀ * ϱ ^ j}

/-- (log(2+Cr))^M / r → 0; the only analytic fact in Lemma J.1. -/
theorem logpow_small (C M c : ℝ) (hC : 0 < C) (hM : 0 < M) (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop, (Real.log (2 + C * r)) ^ M < c * r := by
  -- log(2+Cr) ≤ (2+Cr)^s / s with s = 1/(2M)
  set s := 1 / (2 * M) with hs
  have hspos : 0 < s := by positivity
  have hsM : s * M = 1/2 := by rw [hs]; field_simp
  have key : ∀ r : ℝ, 0 ≤ r → (Real.log (2 + C * r)) ^ M ≤ (1/s)^M * (2 + C * r) ^ (1/2 : ℝ) := by
    intro r hr
    have hb : 1 ≤ 2 + C * r := by nlinarith
    have h1 : Real.log (2 + C * r) ≤ (2 + C * r) ^ s / s := Real.log_le_rpow_div (by linarith) hspos
    have h0 : 0 ≤ Real.log (2 + C * r) := Real.log_nonneg hb
    calc (Real.log (2 + C * r)) ^ M ≤ ((2 + C * r) ^ s / s) ^ M := Real.rpow_le_rpow h0 h1 hM.le
      _ = (1/s)^M * (2 + C * r) ^ (1/2 : ℝ) := by
          rw [div_eq_mul_one_div, mul_comm, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by linarith), hsM]
  set B := (1/s)^M with hB
  have hBpos : 0 < B := by positivity
  filter_upwards [eventually_ge_atTop (max 1 ((2 + C) * (B / c) ^ 2 + 1))] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : (2 + C) * (B / c) ^ 2 + 1 ≤ r := le_trans (le_max_right _ _) hr
  refine lt_of_le_of_lt (key r (by linarith)) ?_
  have h3 : 2 + C * r ≤ (2 + C) * r := by nlinarith
  rw [← Real.sqrt_eq_rpow]
  have h4 : Real.sqrt (2 + C * r) < c * r / B := by
    rw [Real.sqrt_lt' (by positivity)]
    have : (c * r / B) ^ 2 = r * (r / (B / c) ^ 2) := by field_simp
    rw [this]
    have h5 : (2 + C) < r / (B / c) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    nlinarith
  rw [lt_div_iff₀ hBpos] at h4; linarith

/-- **Lemma J.1.** One threshold `R₀` for item 1, depending only on `C_K, M`;
one threshold for `D_f` in item 3, depending only on `C_K, M, c_gap`.
Item 3's lower bound uses `D_f ≤ r₀ ≤ R₀` of §0.5 and `C_K ≥ 1`. -/
theorem J_1 (CK M cgap : ℝ) (hCK : 1 ≤ CK) (hM : 0 < M) (hg0 : 0 < cgap) (hg1 : cgap < 1) :
    ∃ Rthr Dthr : ℝ, ∀ R₀ ϱ : ℝ, Rthr ≤ R₀ → 1 ≤ R₀ → 1 < ϱ →
      (∀ j : ℕ, Jof R₀ ϱ M (CK * (R₀ * ϱ ^ j)) ≤ j) ∧
      (∀ d D : ℝ, 0 ≤ d → d ≤ D → Jof R₀ ϱ M d ≤ Jof R₀ ϱ M D) ∧
      (∀ Df D : ℝ, Dthr ≤ Df → 0 < Df → Df ≤ R₀ → Df ≤ D → ∀ j < Jof R₀ ϱ M D,
          (∀ side, side ≤ CK * (R₀ * ϱ ^ j) → side ≤ (1 - cgap) * D) ∧ Df ≤ CK * (R₀ * ϱ ^ j)) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (logpow_small CK M 1 (by linarith) hM one_pos)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (logpow_small 1 M ((1 - cgap)/CK) one_pos hM (by apply div_pos <;> linarith))
  refine ⟨a, b, fun R₀ ϱ hR hR1 hϱ => ⟨fun j => ?_, fun d D hd hdD => ?_, fun Df D hDf h0 hDR hD j hj => ?_⟩⟩
  · apply Nat.sInf_le
    have h1 : 1 ≤ ϱ ^ j := one_le_pow₀ hϱ.le
    have := ha (R₀ * ϱ ^ j) (by nlinarith)
    simpa using this
  · have hne : {j : ℕ | (Real.log (2 + D)) ^ M < R₀ * ϱ ^ j}.Nonempty := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((Real.log (2 + D)) ^ M) hϱ
      refine ⟨j, lt_of_lt_of_le hj ?_⟩
      have : 0 < ϱ ^ j := by positivity
      nlinarith
    apply Nat.sInf_le
    have hm : (Real.log (2 + D)) ^ M < R₀ * ϱ ^ (Jof R₀ ϱ M D) := Nat.sInf_mem hne
    refine lt_of_le_of_lt ?_ hm
    apply Real.rpow_le_rpow (Real.log_nonneg (by linarith)) _ hM.le
    exact Real.log_le_log (by linarith) (by linarith)
  · have hn := Nat.notMem_of_lt_sInf hj
    simp only [Set.mem_setOf_eq, not_lt] at hn
    have h1 : 1 ≤ ϱ ^ j := one_le_pow₀ hϱ.le
    have hb' := hb D (by linarith)
    rw [one_mul] at hb'
    have h2 : CK * (R₀ * ϱ ^ j) ≤ (1 - cgap) * D := by
      have : R₀ * ϱ ^ j < (1 - cgap) / CK * D := lt_of_le_of_lt hn hb'
      have h3 : CK * (R₀ * ϱ ^ j) < CK * ((1 - cgap) / CK * D) := by
        apply mul_lt_mul_of_pos_left this; linarith
      have h4 : CK * ((1 - cgap) / CK * D) = (1 - cgap) * D := by field_simp
      linarith
    refine ⟨fun side hs => hs.trans h2, ?_⟩
    have : R₀ ≤ R₀ * ϱ ^ j := by nlinarith
    nlinarith

/-- `(1-c)`-gap versus the anchor: sides `≤ R/2`, `R ≤ θd`, `d ≤ D` are prior for `D`. -/
theorem anchor_prior {θ c d D R s : ℝ} (hθ : θ ≤ 1/8) (hc : c ≤ 1/4) (hd0 : 0 ≤ d) (hd : d ≤ D)
    (hR : R ≤ θ * d) (hs : s ≤ R / 2) : s ≤ (1 - c) * D := by nlinarith

/-! ## Part 2. The numbers of J.1 -/

/-- For an extended-real log weight: `(X - a)/b ≤ 1 ↔ X ≤ a + b`. This is (F4) for `𝔪_P`
with `a = p|Q|+C₁|b|²|Q|`, `b = C₂D^{2+σ}`. A weight that vanishes has `X = ⊥`. -/
theorem num_le_one (X : EReal) (a b : ℝ) (hb : 0 < b) :
    (X - (a : EReal)) / (b : EReal) ≤ 1 ↔ X ≤ ((a + b : ℝ) : EReal) := by
  induction X with
  | bot => simp [EReal.bot_div_of_pos_ne_top (by exact_mod_cast hb) (EReal.coe_ne_top b)]
  | top =>
    rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top (by exact_mod_cast hb) (EReal.coe_ne_top b)]
    constructor
    · intro h; exact absurd (top_le_iff.1 h) (by exact_mod_cast EReal.coe_ne_top 1)
    · intro h; exact absurd (top_le_iff.1 h) (EReal.coe_ne_top _)
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_one, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff, div_le_one hb]
    constructor <;> intro h <;> linarith

/-- `𝔪_P(D) ≤ 1 ↔ (F4)` for all cases; the supremum over an empty family is `⊥`. -/
theorem mP_iff {ι : Type*} (X : ι → EReal) (a : ι → ℝ) (b : ℝ) (hb : 0 < b) :
    (⨆ i, (X i - (a i : EReal)) / (b : EReal)) ≤ 1 ↔ ∀ i, X i ≤ ((a i + b : ℝ) : EReal) := by
  rw [iSup_le_iff]; exact forall_congr' fun i => num_le_one _ _ _ hb

/-- `𝔪_L(D) ≤ 1 ↔ (F5)`, written for finite logs (`Z_∘ > 0`): `p|Q| - logZ - H_act|m| ≤ C T`. -/
theorem mL_iff {ι : Type*} (pV lZ Hm : ι → ℝ) (T : ι → ℝ) (C : ℝ) (hC : 0 < C) (hT : ∀ i, 0 < T i) :
    (∀ i, (pV i - lZ i - Hm i) / (C * T i) ≤ 1) ↔ ∀ i, pV i - C * T i ≤ lZ i + Hm i := by
  refine forall_congr' fun i => ?_
  rw [div_le_one (mul_pos hC (hT i))]; constructor <;> intro h <;> linarith

/-- `𝔪_F(D) ≤ 1 ↔ (F3)`, for `Z_∘ > 0` and finite `log 𝒵(F)`; `u = D^{-δ}T_D`. -/
theorem mF_iff {ι : Type*} (lF lZ u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    (∀ i, 1 + (lF i - lZ i + u i) / u i ≤ 1) ↔ ∀ i, lF i ≤ -u i + lZ i := by
  refine forall_congr' fun i => ?_
  rw [show (1 + (lF i - lZ i + u i) / u i ≤ 1) ↔ ((lF i - lZ i + u i) / u i ≤ 0) by constructor <;> intro h <;> linarith,
    div_le_iff₀ (hu i)]
  constructor <;> intro h <;> linarith

/-! ## Part 3. The abstract induction -/

/-- Fixed constants of items 1-3 of §0.8 that the logic uses. -/
structure Fixed where
  cgap : ℝ
  θ : ℝ
  /-- exponent `κ_s/ξ₁ < 1` of the local sides of Theorem G.9 -/
  e₉ : ℝ
  CK : ℝ
  M : ℝ
  cgap_pos : 0 < cgap
  cgap_le : cgap ≤ 1/4
  θ_pos : 0 < θ
  θ_le : θ ≤ 1/8
  e₉_pos : 0 < e₉
  e₉_lt : e₉ < 1
  CK_ge : 1 ≤ CK
  M_pos : 0 < M

/-- The choices of J.3: everything of item 4 as a function of `n`. `e'` is the threshold of §0.5
*without* the bound that contains `L₁`. It may depend on `n` only. -/
structure Choice (K : Fixed) where
  Df : ℕ → ℝ
  e' : ℕ → ℝ
  Df_pos : ∀ n, 1 ≤ Df n
  Df_tend : Tendsto Df atTop atTop
  e'_pos : ∀ n, 0 < e' n

/-- The assertions, at `(n, ε)` and a side. `F` is asserted for sides `≥ 3/2 D_f` only (F.0). -/
structure Asserts where
  Pre : ℕ → ℝ → ℝ → Prop   -- Theorem C.11 (all stages below J(side)), 𝔪_Φ ≤ 1
  Lo  : ℕ → ℝ → ℝ → Prop   -- (F5), 𝔪_L ≤ 1
  P   : ℕ → ℝ → ℝ → Prop   -- (F4), 𝔪_P ≤ 1
  F   : ℕ → ℝ → ℝ → Prop   -- (F3), 𝔪_F ≤ 1 at sides ≥ 3/2 D_f

variable {K : Fixed} (Ch : Choice K) (a : Asserts)

/-- `𝔐(D) ≤ 1`: `𝔪_F` is `0` below `3/2 D_f`. -/
def Asserts.Good (n : ℕ) (ε D : ℝ) : Prop :=
  a.Pre n ε D ∧ a.Lo n ε D ∧ a.P n ε D ∧ (3/2 * Ch.Df n ≤ D → a.F n ε D)

/-- F, P, Lemma F.1 and the prefix on a range of sides `[3/2 D_f, S]`. -/
def Asserts.UpTo (n : ℕ) (ε S : ℝ) : Prop :=
  ∀ d, 3/2 * Ch.Df n ≤ d → d ≤ S → a.Pre n ε d ∧ a.Lo n ε d ∧ a.P n ε d ∧ a.F n ε d

/-- **S-prior(D)** of F.0, the part about sides. The part about constants is `ε < e' n`
(all bounds of §0.5 except the one with `L₁`). The hypotheses of Theorem G.14 are NOT part of it. -/
def Asserts.SPrior (n : ℕ) (ε D : ℝ) : Prop := a.UpTo Ch n ε ((1 - K.cgap) * D)

/-- Torus statements. -/
structure Torus where
  F19 : ℕ → ℝ → ℝ → Prop     -- (F29) at a side
  G9  : ℕ → ℝ → ℕ → Prop     -- Theorem G.9 at the torus side
  G10 : ℕ → ℝ → ℕ → Prop     -- Theorem G.10, circumference
  H   : ℕ → ℝ → ℕ → Prop     -- H.1-H.16, H.14, H.19, H.21, H.22, with microscopic constants

variable (t : Torus)

/-- The local sides of Theorem G.9 at `d`. -/
def g9side (K : Fixed) (d : ℕ) : ℝ := K.CK * (d : ℝ) ^ K.e₉

/-- The inputs whose thresholds are taken at fixed `n`: F.19, G.9, G.10, Part H.
Each threshold is a function of `n` only: it may not depend on `ε`. -/
structure TorusInputs : Prop where
  /-- Proposition F.19: at fixed constants up to `R₀`, uniformly in `ε`, conditional on S-prior(s) only. -/
  F_19 : ∀ n, ∃ s₀ : ℝ, ∀ ε s, 0 < ε → ε < Ch.e' n → s₀ ≤ s → a.SPrior Ch n ε s → t.F19 n ε s
  /-- Theorem G.9: threshold fixed before `D_f` (items 1-3), so the same `d₉` for all `n`. -/
  G_9 : ∃ d₉ : ℕ, ∀ n ε (d : ℕ), 0 < ε → ε < Ch.e' n → d₉ ≤ d → Even d →
      a.UpTo Ch n ε (g9side K d) → t.G9 n ε d
  /-- Theorem G.10 at `L`: F, P, F.1 on `[3/2 D_f, L/2]`, F.19 at the side `ℓ ∈ [L/2 - b₁, L/2]`, G.9(d) at `L`. -/
  G_10 : ∃ b₁ : ℝ, 0 ≤ b₁ ∧ ∀ n, ∃ L₀ : ℕ, ∀ ε (L : ℕ), 0 < ε → ε < Ch.e' n → L₀ ≤ L → Even L →
      a.UpTo Ch n ε ((L : ℝ)/2) → (∀ ℓ : ℝ, (L : ℝ)/2 - b₁ ≤ ℓ → ℓ ≤ (L : ℝ)/2 → t.F19 n ε ℓ) →
      t.G9 n ε L → t.G10 n ε L
  /-- Part H at `L`: Theorem G.10 at `L` and the prefix of C.11 with `J(L)`; no other side.
  The prefix is a consequence of F.1 and F at sides `≤ 2(log(2+L))^M`, here `≤ L/2`. -/
  H_ : ∀ n, ∃ L₀ : ℕ, ∀ ε (L : ℕ), 0 < ε → ε < Ch.e' n → L₀ ≤ L → Even L →
      a.UpTo Ch n ε ((L : ℝ)/2) → t.G10 n ε L → t.H n ε L

/-- Property that defines `L₁` in G.3. -/
def IsL₁ (n : ℕ) (L₁ : ℕ) : Prop :=
  ∀ ε (R : ℕ), 0 < ε → ε < Ch.e' n → L₁ ≤ R → Even R → a.UpTo Ch n ε ((R : ℝ)/2) →
    t.G10 n ε R ∧ t.H n ε R

theorem UpTo_mono {n : ℕ} {ε S S' : ℝ} (h : S' ≤ S) (H : a.UpTo Ch n ε S) : a.UpTo Ch n ε S' :=
  fun d h1 h2 => H d h1 (h2.trans h)

/-- `C_K d^{e₉} ≤ c d` for large `d`. -/
theorem g9side_small (K : Fixed) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → g9side K d ≤ c * d := by
  have he : 0 < 1 - K.e₉ := by linarith [K.e₉_lt]
  have h := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (h.eventually_ge_atTop (K.CK / c))
  refine ⟨max d₀ 1, fun d hd => ?_⟩
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (le_trans (le_max_right _ _) hd)
  have h2 : K.CK / c ≤ (d:ℝ) ^ (1 - K.e₉) := hd₀ d (le_trans (le_max_left _ _) hd)
  have h3 : (d:ℝ) = (d:ℝ) ^ (1 - K.e₉) * (d:ℝ) ^ K.e₉ := by
    rw [← Real.rpow_add (by linarith)]; simp
  have h4 : 0 < (d:ℝ) ^ K.e₉ := by positivity
  unfold g9side
  rw [div_le_iff₀ hc] at h2
  calc K.CK * (d:ℝ) ^ K.e₉ ≤ ((d:ℝ) ^ (1 - K.e₉) * c) * (d:ℝ) ^ K.e₉ := by gcongr
    _ = c * ((d:ℝ) ^ (1 - K.e₉) * (d:ℝ) ^ K.e₉) := by ring
    _ = c * d := by rw [← h3]

/-- **G.3: `L₁` exists**, as a function of `n` alone. F.19 is used at `ℓ ≤ R/2` under S-prior(ℓ) only;
no statement of Part H at a smaller side, no bound of §0.5 with `L₁`, no assertion above `R/2`. -/
theorem exists_L₁ (I : TorusInputs Ch a t) (n : ℕ) : ∃ L₁, IsL₁ Ch a t n L₁ := by
  obtain ⟨s₀, h19⟩ := I.F_19 n
  obtain ⟨d₉, h9⟩ := I.G_9
  obtain ⟨b₁, hb₁, h10⟩ := I.G_10
  obtain ⟨L₀, h10⟩ := h10 n
  obtain ⟨L₀', hH⟩ := I.H_ n
  obtain ⟨g, hg⟩ := g9side_small K (1/2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (s₀ + b₁))
  refine ⟨max (max d₉ L₀) (max L₀' (max g m)), fun ε R he0 he hR hev hU => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hR
  have r5' : 2 * (s₀ + b₁) ≤ (R:ℝ) := hm.trans (by exact_mod_cast r5)
  have g9 : t.G9 n ε R := h9 n ε R he0 he r1 hev (UpTo_mono Ch a (by have := hg R r4; linarith) hU)
  have g10 : t.G10 n ε R := by
    refine h10 ε R he0 he r2 hev hU (fun ℓ hl hl' => h19 ε ℓ he0 he (by linarith) ?_) g9
    refine UpTo_mono Ch a ?_ hU
    have : 0 ≤ (R:ℝ) := Nat.cast_nonneg R
    by_cases h0 : 0 ≤ ℓ
    · nlinarith [K.cgap_pos]
    · push_neg at h0; nlinarith [K.cgap_le]
  exact ⟨g10, hH ε R he0 he r3 hev hU g10⟩

/-- `L₁(n)`, chosen after the constants up to `R₀` and before `ε`. -/
def L₁ (I : TorusInputs Ch a t) (n : ℕ) : ℕ := Classical.choose (exists_L₁ Ch a t I n)
theorem L₁_spec (I : TorusInputs Ch a t) (n : ℕ) : IsL₁ Ch a t n (L₁ Ch a t I n) :=
  Classical.choose_spec (exists_L₁ Ch a t I n)

/-- The full hopping threshold of §0.5: `e(n) = min(e'(n), (4L₁/θ)^{-4})`; `max 1` only avoids `L₁ = 0`. -/
def e (I : TorusInputs Ch a t) (n : ℕ) : ℝ :=
  min (Ch.e' n) (((4 * (max 1 (L₁ Ch a t I n) : ℕ) / K.θ) ^ 4)⁻¹)

theorem e_pos (I : TorusInputs Ch a t) (n : ℕ) : 0 < e Ch a t I n := by
  refine lt_min (Ch.e'_pos n) (inv_pos.2 (pow_pos (div_pos ?_ K.θ_pos) 4))
  have : (1:ℝ) ≤ ((max 1 (L₁ Ch a t I n) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

/-- **The hypotheses of Theorem G.14 at a torus of side `d`** (G.3, line 2912): those of G.9 at `d`,
and, if `d` is large (`d > D_*`), G.10 and Part H at an even anchor `R ∈ [θd/2, θd]` with `R ≥ L₁`.
`Dstar` is `D_* ≥ 4L₁/θ`; (G7) `ε ≤ D_*^{-4}` is the condition on small sides. -/
def HypG14 (I : TorusInputs Ch a t) (n : ℕ) (ε : ℝ) (d : ℕ) : Prop :=
  a.UpTo Ch n ε (g9side K d) ∧
  (ε ≤ ((4 * (max 1 (L₁ Ch a t I n) : ℕ) / K.θ) ^ 4)⁻¹) ∧
  (4 * (max 1 (L₁ Ch a t I n) : ℕ) / K.θ < d →
    ∃ R : ℕ, Even R ∧ K.θ * d / 2 ≤ R ∧ (R:ℝ) ≤ K.θ * d ∧ t.G10 n ε R ∧ t.H n ε R)

/-- An even integer in `[x/2, x]` for `x ≥ 4`. -/
theorem exists_even {x : ℝ} (hx : 4 ≤ x) : ∃ R : ℕ, Even R ∧ x / 2 ≤ R ∧ (R:ℝ) ≤ x := by
  refine ⟨2 * ⌊x/2⌋₊, even_two_mul _, ?_, ?_⟩
  · have := Nat.lt_floor_add_one (x/2); push_cast; linarith
  · have := Nat.floor_le (show 0 ≤ x/2 by linarith); push_cast; linarith

/-- **J.3 step 2, supply.** If F, P, F.1, C.11 hold on `[3/2 D_f, (1-c_gap)D]`, then the hypotheses of
Theorem G.14 hold at every torus of side `d ≤ D` for which `C_K d^{e₉} ≤ (1-c_gap)D`. (The text needs
`d ≤ (1-c_gap)D` only; the supply works up to `D` itself.) The anchor needs sides `≤ θd/2`. -/
theorem supply_G14 (I : TorusInputs Ch a t) {n : ℕ} {ε D : ℝ} {d : ℕ} (h0 : 0 < ε)
    (he : ε < e Ch a t I n) (hS : a.SPrior Ch n ε D) (hd : (d:ℝ) ≤ D)
    (h9 : g9side K d ≤ (1 - K.cgap) * D) : HypG14 Ch a t I n ε d := by
  refine ⟨UpTo_mono Ch a h9 hS, (he.trans_le (min_le_right _ _)).le, fun hbig => ?_⟩
  have hL : (1:ℝ) ≤ ((max 1 (L₁ Ch a t I n) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hbig' : 4 * ((max 1 (L₁ Ch a t I n) : ℕ) : ℝ) < K.θ * d := by
    rw [div_lt_iff₀ K.θ_pos] at hbig; linarith
  obtain ⟨R, hev, h1, h2⟩ := exists_even (show 4 ≤ K.θ * d by linarith)
  have hR : L₁ Ch a t I n ≤ R := by
    have h3 : ((max 1 (L₁ Ch a t I n) : ℕ) : ℝ) ≤ R := by linarith
    exact (le_max_right 1 _).trans (by exact_mod_cast h3)
  have hU : a.UpTo Ch n ε ((R:ℝ)/2) :=
    UpTo_mono Ch a (anchor_prior K.θ_le K.cgap_le (Nat.cast_nonneg d) hd h2 le_rfl) hS
  obtain ⟨g, h⟩ := L₁_spec Ch a t I n ε R h0 (he.trans_le (min_le_left _ _)) hR hev hU
  exact ⟨R, hev, h1, h2, g, h⟩

/-! ### Sequences of candidates (J.3) -/

/-- A point of a sequence: `(n_k, ε_k, D_k)`. -/
abbrev Sq := ℕ → ℕ × ℝ × ℝ

/-- A *sequence of candidates*, exactly as in J.3. -/
structure Cand (I : TorusInputs Ch a t) (s : Sq) : Prop where
  tend : Tendsto (fun k => (s k).1) atTop atTop
  pos : ∀ k, 0 < (s k).2.1
  small : ∀ k, (s k).2.1 < e Ch a t I (s k).1
  side : ∀ k, Ch.Df (s k).1 ≤ (s k).2.2
  prior : ∀ k d, Ch.Df (s k).1 ≤ d → d ≤ (1 - K.cgap) * (s k).2.2 → a.Good Ch (s k).1 (s k).2.1 d

theorem Cand.sub {I : TorusInputs Ch a t} {s : Sq} (h : Cand Ch a t I s) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Cand Ch a t I (s ∘ φ) :=
  ⟨h.tend.comp hφ.tendsto_atTop, fun k => h.pos _, fun k => h.small _, fun k => h.side _,
    fun k => h.prior _⟩

/-- "Necessarily `D_k → ∞`." -/
theorem Cand.D_tend {I : TorusInputs Ch a t} {s : Sq} (h : Cand Ch a t I s) :
    Tendsto (fun k => (s k).2.2) atTop atTop :=
  tendsto_atTop_mono h.side (Ch.Df_tend.comp h.tend)

/-- Candidates satisfy S-prior. The converse is false on `[D_f, 3/2 D_f)`. -/
theorem Cand.sprior {I : TorusInputs Ch a t} {s : Sq} (h : Cand Ch a t I s) (k : ℕ) :
    a.SPrior Ch (s k).1 (s k).2.1 (s k).2.2 := fun d h1 h2 => by
  have := Ch.Df_pos (s k).1
  obtain ⟨x, y, z, w⟩ := h.prior k d (by linarith) h2
  exact ⟨x, y, z, w h1⟩

/-- Asymptotic statements along a sequence; `D17` is Theorem D.17 (near-cubes of side `D - O(1)` included),
`D19` for `λ > 0`, `D20` for `λ = 0`, `G17` the unmarked upper (G35) at the side named, `G20` the sharp clause. -/
structure SeqSt where
  D17 : Sq → Prop
  D19 : Sq → Prop
  D20 : Sq → Prop
  G17 : Sq → Prop
  G20 : Sq → Prop

variable (q : SeqSt)

/-- The standing assumption after (GP) in D.0, along a sequence: the hypotheses of Theorem G.14 at
every torus of side at most `(1-c_gap)D_k` and at least `d₀`; `d₀` is fixed (items 1-3). -/
def Standing (I : TorusInputs Ch a t) (d₀ : ℕ) (s : Sq) : Prop :=
  ∀ k (d : ℕ), d₀ ≤ d → Even d → (d:ℝ) ≤ (1 - K.cgap) * (s k).2.2 → HypG14 Ch a t I (s k).1 (s k).2.1 d

/-- "For all `k`" version of an assertion along a sequence. -/
def Along (Q : ℕ → ℝ → ℝ → Prop) (s : Sq) : Prop := ∀ k, Q (s k).1 (s k).2.1 (s k).2.2

/-- "There is no sequence along which `Q` fails." -/
def NoFail (Q : ℕ → ℝ → ℝ → Prop) (s : Sq) : Prop := ¬ Along (fun n ε D => ¬ Q n ε D) s

/-- The implications at the side `D` (J.3, steps 1 and 3-8), with the hypotheses the text states.
The sequence is a sequence of candidates, which gives S-prior (`Cand.sprior`) and the bounds of §0.5.
`d₀` is any fixed number: the tori used have sides tending to infinity, so tori below `d₀` do not occur. -/
structure SideInputs (I : TorusInputs Ch a t) : Prop where
  /-- step 1: Theorem B.10 and Lemma F.1 at sides `≤ C_K(log(2+D))^M`, A.8, A.10 ⇒ Theorem C.11 at `D`. -/
  step1 : ∀ s, Cand Ch a t I s →
    (∀ k, a.UpTo Ch (s k).1 (s k).2.1 (K.CK * (Real.log (2 + (s k).2.2)) ^ K.M)) → NoFail a.Pre s
  /-- step 3: Theorem D.17: S-prior, the prefix at `D`, the standing assumption. -/
  step3 : ∀ s d₀, Cand Ch a t I s → Along a.Pre s → Standing Ch a t I d₀ s → q.D17 s
  /-- step 4: D.19 follows from D.17; D.20 from (P5), i.e. from the inputs of step 3 without D.17. -/
  step4a : ∀ s d₀, Cand Ch a t I s → Along a.Pre s → Standing Ch a t I d₀ s → q.D17 s → q.D19 s
  step4b : ∀ s d₀, Cand Ch a t I s → Along a.Pre s → Standing Ch a t I d₀ s → q.D20 s
  /-- step 4: Lemma F.1 at `D` (all `λ ∈ [0,∞]` and the band). -/
  step4 : ∀ s, Cand Ch a t I s → Along a.Pre s → q.D17 s → q.D19 s → q.D20 s → NoFail a.Lo s
  /-- step 6: G.17 and G.20 need S-prior and G.14 at tori, no assertion at `D`. -/
  step6a : ∀ s d₀, Cand Ch a t I s → Along a.Pre s → Standing Ch a t I d₀ s → q.G17 s
  step6b : ∀ s d₀, Cand Ch a t I s → Along a.Pre s → Standing Ch a t I d₀ s → q.G20 s
  /-- step 7: Theorem F.20. Uses 1 and 6, neither F nor F.1 at `D`. -/
  step7 : ∀ s, Cand Ch a t I s → Along a.Pre s → q.G17 s → NoFail a.P s
  /-- step 8: Theorem F.22. Uses 1, 3, 4, 6. Assertion P at `D` is not a hypothesis. -/
  step8 : ∀ s, Cand Ch a t I s → Along a.Pre s → q.D17 s → q.D19 s → q.D20 s → Along a.Lo s → q.G20 s →
    NoFail a.F s

/-- J.3: "It holds for all large `n`, since otherwise the exceptional `n` would form a sequence". -/
theorem eventually_of_noFail {Q : ℕ → ℝ → ℝ → Prop} {s : Sq}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → NoFail Q (s ∘ φ)) :
    ∀ᶠ k in atTop, Q (s k).1 (s k).2.1 (s k).2.2 := by
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hc
  exact h φ hφ (fun k => hbad k)

/-- From "eventually along `s`" to "along the tail". -/
theorem tail {s : Sq} {Q : ℕ → Prop} (h : ∀ᶠ k in atTop, Q k) :
    ∃ m, ∀ k, Q (k + m) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  exact ⟨m, fun k => hm _ (Nat.le_add_left _ _)⟩

theorem strictMono_shift (m : ℕ) : StrictMono (fun k : ℕ => k + m) := fun _ _ h => by
  simpa using h

/-- **Steps 1-8 in the binding order**: along every sequence of candidates `𝔐(D_k) ≤ 1` eventually. -/
theorem steps (I : TorusInputs Ch a t) (J : SideInputs Ch a t q I) (s : Sq)
    (hs : Cand Ch a t I s) : ∀ᶠ k in atTop, a.Good Ch (s k).1 (s k).2.1 (s k).2.2 := by
  -- it suffices to find a subsequence argument for each assertion; first pass to a tail for logs
  have hlog : ∀ᶠ k in atTop, K.CK * (Real.log (2 + (s k).2.2)) ^ K.M ≤ (1 - K.cgap) * (s k).2.2 := by
    have hc : 0 < (1 - K.cgap) / K.CK := by
      apply div_pos <;> linarith [K.cgap_le, K.CK_ge]
    have h := hs.D_tend.eventually (logpow_small 1 K.M _ one_pos K.M_pos hc)
    filter_upwards [h] with k hk
    rw [one_mul] at hk
    have hCK : 0 < K.CK := by linarith [K.CK_ge]
    have := mul_lt_mul_of_pos_left hk hCK
    have e1 : K.CK * ((1 - K.cgap) / K.CK * (s k).2.2) = (1 - K.cgap) * (s k).2.2 := by field_simp
    linarith
  -- step 1
  have h1 : ∀ᶠ k in atTop, a.Pre (s k).1 (s k).2.1 (s k).2.2 := by
    obtain ⟨m, hm⟩ := tail (s := s) hlog
    have h1' : ∀ᶠ k in atTop, a.Pre (s (k+m)).1 (s (k+m)).2.1 (s (k+m)).2.2 := by
      refine eventually_of_noFail (s := s ∘ fun k => k + m) (fun φ hφ => ?_)
      refine J.step1 _ ((hs.sub Ch a t (strictMono_shift m)).sub Ch a t hφ) (fun k => ?_)
      exact UpTo_mono Ch a (hm (φ k)) (hs.sprior Ch a t (φ k + m))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1'
    refine eventually_atTop.2 ⟨N + m, fun k hk => ?_⟩
    have := hN (k - m) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  obtain ⟨m, hm⟩ := tail (s := s) h1
  -- step 2: the standing assumption along every subsequence of the tail
  obtain ⟨g, hg⟩ := g9side_small K 1 one_pos
  set u : Sq := s ∘ fun k => k + m with hu
  have hc : Cand Ch a t I u := hs.sub Ch a t (strictMono_shift m)
  have hPre : Along a.Pre u := hm
  have hSt : ∀ φ : ℕ → ℕ, StrictMono φ → Standing Ch a t I g (u ∘ φ) := by
    intro φ hφ k d hd _ hdD
    have hcc := hc.sub Ch a t hφ
    have hD : 1 ≤ ((u ∘ φ) k).2.2 := (Ch.Df_pos _).trans (hcc.side k)
    refine supply_G14 Ch a t I (hcc.pos k) (hcc.small k) (hcc.sprior Ch a t k) ?_ ?_
    · nlinarith [K.cgap_pos]
    · have := hg d hd; linarith
  -- steps 3, 4
  have h4 : ∀ᶠ k in atTop, a.Lo (u k).1 (u k).2.1 (u k).2.2 := by
    refine eventually_of_noFail (fun φ hφ => ?_)
    have c := hc.sub Ch a t hφ
    have p : Along a.Pre (u ∘ φ) := fun k => hPre (φ k)
    have d17 := J.step3 _ g c p (hSt φ hφ)
    exact J.step4 _ c p d17 (J.step4a _ g c p (hSt φ hφ) d17) (J.step4b _ g c p (hSt φ hφ))
  obtain ⟨m', hm'⟩ := tail (s := u) h4
  -- steps 6, 7
  have h7 : ∀ᶠ k in atTop, a.P (u k).1 (u k).2.1 (u k).2.2 := by
    refine eventually_of_noFail (fun φ hφ => ?_)
    have c := hc.sub Ch a t hφ
    have p : Along a.Pre (u ∘ φ) := fun k => hPre (φ k)
    exact J.step7 _ c p (J.step6a _ g c p (hSt φ hφ))
  -- steps 6, 8
  have h8 : ∀ᶠ k in atTop, a.F (u (k+m')).1 (u (k+m')).2.1 (u (k+m')).2.2 := by
    refine eventually_of_noFail (s := u ∘ fun k => k + m') (fun φ hφ => ?_)
    have hψ : StrictMono ((fun k => k + m') ∘ φ) := (strictMono_shift m').comp hφ
    have c := hc.sub Ch a t hψ
    have st := hSt _ hψ
    have p : Along a.Pre (u ∘ ((fun k => k + m') ∘ φ)) := fun k => hPre _
    have l : Along a.Lo (u ∘ ((fun k => k + m') ∘ φ)) := fun k => hm' (φ k)
    have d17 := J.step3 _ g c p st
    exact J.step8 _ c p d17 (J.step4a _ g c p st d17) (J.step4b _ g c p st) l (J.step6b _ g c p st)
  -- collect
  obtain ⟨N4, H4⟩ := eventually_atTop.1 h4
  obtain ⟨N7, H7⟩ := eventually_atTop.1 h7
  obtain ⟨N8, H8⟩ := eventually_atTop.1 h8
  refine eventually_atTop.2 ⟨N4 + N7 + N8 + m' + m, fun k hk => ?_⟩
  have e1 : s k = u (k - m) := by simp only [hu, Function.comp]; rw [Nat.sub_add_cancel (by omega)]
  have e2 : u (k - m) = u (k - m - m' + m') := by rw [Nat.sub_add_cancel (by omega)]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  · rw [e1]; exact hPre _
  · rw [e1]; exact H4 _ (by omega)
  · rw [e1]; exact H7 _ (by omega)
  · rw [e1, e2]; exact H8 _ (by omega)

/-- **Proposition J.2.** There is `n` such that `𝔐(D) ≤ 1` for every `0 < ε < e(n)` and every `D ≥ D_f(n)`. -/
theorem J_2 (I : TorusInputs Ch a t) (J : SideInputs Ch a t q I) :
    ∃ n, ∀ ε D, 0 < ε → ε < e Ch a t I n → Ch.Df n ≤ D → a.Good Ch n ε D := by
  by_contra hcon
  push_neg at hcon
  have hch : ∀ n, ∃ ε D, 0 < ε ∧ ε < e Ch a t I n ∧ Ch.Df n ≤ D ∧ ¬ a.Good Ch n ε D ∧
      ∀ d, Ch.Df n ≤ d → d ≤ (1 - K.cgap) * D → a.Good Ch n ε d := by
    intro n
    obtain ⟨ε, D, h0, h1, h2, h3⟩ := hcon n
    obtain ⟨D', hD', hmin⟩ := exists_almost_minimal
      (Bad := {D | Ch.Df n ≤ D ∧ ¬ a.Good Ch n ε D}) (lt_of_lt_of_le one_pos (Ch.Df_pos n))
      K.cgap_pos (lt_of_le_of_lt K.cgap_le (by norm_num)) (fun D h => h.1) ⟨D, h2, h3⟩
    refine ⟨ε, D', h0, h1, hD'.1, hD'.2, fun d hd hd' => ?_⟩
    by_contra hg
    exact hmin d hd' ⟨hd, hg⟩
  choose ε D h0 h1 h2 h3 h4 using hch
  have hs : Cand Ch a t I (fun n => (n, ε n, D n)) :=
    ⟨tendsto_id, h0, h1, h2, fun k d hd hd' => h4 k d hd hd'⟩
  obtain ⟨n, hn⟩ := (steps Ch a t q I J _ hs).exists
  exact h3 n hn

/-- **J.4, steps 1-3.** At the `n` of J.2 and every `ε < e(n)`: Theorem G.10 and Part H at every large
even circumference. The threshold is `L₁(n)`; it does not depend on `ε`. F.19 enters inside `L₁_spec`. -/
theorem J_4 (I : TorusInputs Ch a t) (J : SideInputs Ch a t q I) :
    ∃ n, ∃ L₀ : ℕ, ∀ ε, 0 < ε → ε < e Ch a t I n → ∀ L : ℕ, L₀ ≤ L → Even L →
      t.G10 n ε L ∧ t.H n ε L := by
  obtain ⟨n, hn⟩ := J_2 Ch a t q I J
  refine ⟨n, L₁ Ch a t I n, fun ε h0 h1 L hL hev => ?_⟩
  refine L₁_spec Ch a t I n ε L h0 (h1.trans_le (min_le_left _ _)) hL hev (fun d hd _ => ?_)
  have := Ch.Df_pos n
  obtain ⟨x, y, z, w⟩ := hn ε d h0 h1 (by linarith)
  exact ⟨x, y, z, w hd⟩

/-- **Theorem 0.1 from J.4 and Theorem I.16.** `Concl ε` is the conclusion of Theorem 0.1 at the hopping `ε`.
In `I16` the threshold may depend on `n` (through the slope range `μ'_* ≤ μ_act(n)`, H.0), not on `L`. -/
theorem theorem_0_1 (I : TorusInputs Ch a t) (J : SideInputs Ch a t q I) (Concl : ℝ → Prop)
    (I16 : ∀ n, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → Even L → t.H n ε L) → Concl ε) :
    ∃ εs > 0, ∀ ε, 0 < ε → ε < εs → Concl ε := by
  obtain ⟨n, L₀, h⟩ := J_4 Ch a t q I J
  obtain ⟨ε₀, hp, h16⟩ := I16 n
  refine ⟨min ε₀ (e Ch a t I n), lt_min hp (e_pos Ch a t I n), fun ε h0 h1 => ?_⟩
  exact h16 ε h0 (h1.trans_le (min_le_left _ _))
    ⟨L₀, fun L hL hev => (h ε h0 (h1.trans_le (min_le_right _ _)) L hL hev).2⟩

/-! ## Non-vacuity -/

/-- The hypotheses are consistent (all assertions true); so `theorem_0_1` is not vacuous.
This says nothing about the model. -/
theorem inputs_consistent : ∃ (a : Asserts) (t : Torus) (q : SeqSt) (I : TorusInputs Ch a t),
    SideInputs Ch a t q I := by
  let a : Asserts := ⟨fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩
  let t : Torus := ⟨fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩
  let q : SeqSt := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
  have I : TorusInputs Ch a t :=
    ⟨fun _ => ⟨0, fun _ _ _ _ _ _ => trivial⟩, ⟨0, fun _ _ _ _ _ _ _ _ => trivial⟩,
     ⟨0, le_rfl, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ => trivial⟩⟩, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ => trivial⟩⟩
  have nf : ∀ s : Sq, NoFail (fun _ _ _ => True) s := fun s h => h 0 trivial
  exact ⟨a, t, q, I, ⟨fun s _ _ => nf s, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun s _ _ _ _ _ => nf s, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
    fun s _ _ _ => nf s, fun s _ _ _ _ _ _ _ => nf s⟩⟩

#print axioms J_1
#print axioms theorem_0_1
#print axioms inputs_consistent
#print axioms mP_iff
end FH.J
