/-
FH.GR_10: **Theorem G.10** from a named core: `Rules10` (Step 1: Lemma B.7, reversed slab, crude bound; Steps 2, 3: the two rules by assertion F, and the cutting
of a terminal state by assertion P, Proposition F.19, Lemma B.7), and Theorem G.9(d) at `d = 𝖩 = L`. Proved: `p_L` exists, (G21), (G22), (G23), the sum
(G24) with no term left in `𝖩`, absorption (Step 4), (G20).
Deviation: the slope is in `I_L`, not only in `I_{L/2}` as in `G_10`, since Theorem G.9 at `L` is used; the choice of `L₁` needs no more (`exists_L1L`).
No axioms, no `sorry`.
-/
import FH.GR_9b
import FH.G_Fin
import FH.GR_Frame
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG FHG.Fin
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- `G_10` with the slope in `I_L` -/
def G_10L (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  C25 rk (prm M F { q with ε := ε } μ m) ⊤ 0 Fld.zero (Pref M F { q with ε := ε } μ L) q.r₀ (topR F q L) q.Λ 1 L J

/-- what Step 1 provides on one torus: `F u` = log of the open slab of height `u`, `N = L²` -/
structure Slab (Z : ℕ → ℝ≥0∞) (L : ℕ) (C : ℝ) (Fu : ℕ → ℝ) : Prop where
  sub : ∀ u v, 1 ≤ u → 1 ≤ v → Fu (u + v) ≤ Fu u + Fu v + C * (L : ℝ) ^ 2
  /-- matrix between end words, `4^N` words; `2n` slabs glued, every second one reversed; periodic closing of two -/
  mat : ∀ u, 1 ≤ u → ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (n : ℝ) ≤ Real.exp (2 * (L : ℝ) ^ 2) ∧ ∑ i, ∑ j, A i j = Real.exp (Fu u) ∧
    (∀ k : ℕ, Real.exp (-(C * (k + 1) * (L : ℝ) ^ 2)) * tot A (k + 1) ≤ Real.exp (Fu (2 * (k + 1) * u : ℕ))) ∧
    er (Real.exp (-(C * (L : ℝ) ^ 2)) * (Aᵀ * A).trace) ≤ Z (2 * u)
  /-- a period `L` cut open -/
  opn : Z L ≤ er (Real.exp (Fu L + C * (L : ℝ) ^ 2))
  fin : ∀ J, 1 ≤ J → Z J ≠ ⊤
/-- a state system of Steps 2 and 3 for one weighted integral: `val` its value, `f` the number of retained failures, `r` the order of the rules -/
structure States (Fu : ℕ → ℝ) (Z0 p ℓ T s2 C c0 : ℝ) (L J : ℕ) (W : ℝ≥0∞) where
  α : Type
  val : α → ℝ
  f : α → ℕ
  r : α → α → Prop
  wf : WellFounded r
  a0 : α
  root : f a0 = 0 ∧ W ≤ er (val a0)
  step : ∀ a, (f a = 0 ∧ val a ≤ Z0) ∨
    -- terminal state with `f ≥ 1`: intervals between marked slabs, then cubes, strips, seams, discarded flags, `F_19` in the selected cubes
    (1 ≤ f a ∧ ∃ (us : List ℕ) (Jm : ℕ), us.length ≤ 4 * f a ∧ (∀ u ∈ us, 1 ≤ u) ∧ us.sum + Jm = J ∧ Jm ≤ 4 * f a * L ∧
      val a ≤ Real.exp ((us.map Fu).sum + p * L ^ 2 * Jm + C * f a * s2 - c0 * f a * T)) ∨
    -- Rule A or B
    ∃ (ex : Finset α) (w : α → ℝ) (b : α), (∀ x ∈ ex, r x a ∧ 0 ≤ w x ∧ f x = f a) ∧ ∑ x ∈ ex, w x ≤ 1 / 4 ∧ r b a ∧ f b = f a + 1 ∧
      val a ≤ ∑ x ∈ ex, w x * val x + Real.exp ℓ * val b
/-- NAMED. Step 1 (cutting, gluing, the reversed slab) for the actual slab function `F(u)`, and Steps 2, 3 with this same `F(u)` for every graph and flag
family; `W` the weighted integral. (One assumption: Steps 2, 3 for an arbitrary function with the properties of `Slab` would be false for large `𝖩`.) Constants before `ε` and `L`; they may depend on `q` and on `c` of F.19 -/
def Rules10 (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ C > 0, ∃ c0 > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  let P := prm M F { q with ε := ε } μ m
  let Φ := Pref M F { q with ε := ε } μ L
  ∃ Fu, Slab (fun J => Zper P 0 Fld.zero Φ L J) L C Fu ∧ ∀ (G : Graph) (Fl : List Flag), GraphOkT L J G → FlagsOkT q.r₀ (topR F q L) L J Fl →
    Nonempty (States Fu (Zper P 0 Fld.zero Φ L J).toReal P.p (L : ℝ) ((L : ℝ) ^ (3 - 2 * F.γ)) ((L : ℝ) ^ (2 + F.σ)) C c0 L J
      (er (Real.exp (-(q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum))) *
        ZT P 0 Fld.zero Φ L J G (fun h => (Fl.map fun F => F.probR P ⊤ (h.rec' rk)).prod)))

theorem small_pow {u v : ℝ} (h : u < v) (C : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ x : ℝ in atTop, C * x ^ u ≤ e * x ^ v := by
  have h1 := (tendsto_rpow_neg_atTop (sub_pos.2 h)).const_mul |C|
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const he, eventually_gt_atTop 0] with x hx h0
  have e1 : x ^ u = x ^ (-(v - u)) * x ^ v := by rw [← Real.rpow_add h0]; congr 1; ring
  have hv := Real.rpow_pos_of_pos h0 v
  have hu := Real.rpow_pos_of_pos h0 u
  calc C * x ^ u ≤ |C| * x ^ u := by gcongr; exact le_abs_self C
    _ = |C| * x ^ (-(v - u)) * x ^ v := by rw [e1]; ring
    _ ≤ e * x ^ v := by gcongr

/-! ## Step 1 -/

/-- (G21) with `p_L = inf_u (F(u)+C)/u`; no limit is needed: compare `F(2uv)` from both sides -/
theorem G21' {F : ℕ → ℝ} {C : ℝ} (sub : ∀ u v, 1 ≤ u → 1 ≤ v → F (u + v) ≤ F u + F v + C)
    (ref : ∀ n u, 1 ≤ n → 1 ≤ u → 2 * n * F u - 2 * n * C ≤ F (2 * n * u)) : ∃ p : ℝ, ∀ u, 1 ≤ u → u * p - C ≤ F u ∧ F u ≤ u * p + C := by
  have hC : ∀ (n u : ℕ), 1 ≤ u → F ((n + 1) * u) ≤ (n + 1) * F u + n * C := by
    intro n u hu
    induction n with
    | zero => simp
    | succ n ih =>
      have := sub ((n + 1) * u) u (by nlinarith) hu
      rw [show (n + 1 + 1) * u = (n + 1) * u + u by ring]; push_cast; linarith
  have C0 : 0 ≤ C := by
    have a := hC 1 1 le_rfl; have b := ref 1 1 le_rfl le_rfl
    norm_num at a b; linarith
  have cmp : ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (F u - C) / u ≤ (F v + C) / v := by
    intro u v hu hv
    have u0 : (0 : ℝ) < u := by exact_mod_cast hu
    have v0 : (0 : ℝ) < v := by exact_mod_cast hv
    have a := ref v u hv hu
    have b := hC (2 * u - 1) v hv
    rw [show 2 * u - 1 + 1 = 2 * u by omega, show 2 * u * v = 2 * v * u by ring] at b
    have e : ((2 * u - 1 : ℕ) : ℝ) = 2 * u - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at b
    rw [div_le_div_iff₀ u0 v0]; nlinarith
  have bd : BddBelow (Set.range fun v : ℕ => (F (v + 1) + C) / ((v + 1 : ℕ) : ℝ)) :=
    ⟨(F 1 - C) / ((1 : ℕ) : ℝ), by rintro _ ⟨v, rfl⟩; exact cmp 1 (v + 1) le_rfl (by omega)⟩
  refine ⟨⨅ v : ℕ, (F (v + 1) + C) / ((v + 1 : ℕ) : ℝ), fun u hu => ?_⟩
  have u0 : (0 : ℝ) < u := by exact_mod_cast hu
  constructor
  · have h := ciInf_le bd (u - 1)
    simp only [Nat.sub_add_cancel hu] at h
    rw [le_div_iff₀ u0] at h; linarith
  · have h : (F u - C) / u ≤ ⨅ v : ℕ, (F (v + 1) + C) / ((v + 1 : ℕ) : ℝ) := le_ciInf fun v => cmp u (v + 1) hu (by omega)
    rw [div_le_iff₀ u0] at h; linarith

/-- the pressure at circumference `L` with (G21), (G22) -/
theorem step1 {Z : ℕ → ℝ≥0∞} {L : ℕ} {C : ℝ} {Fu : ℕ → ℝ} (hC : 0 < C) (hL : 1 ≤ L) (S : Slab Z L C Fu) : ∃ pL : ℝ,
    (∀ u, 1 ≤ u → u * pL - (C + 4) * (L : ℝ) ^ 2 ≤ Fu u ∧ Fu u ≤ u * pL + (C + 4) * (L : ℝ) ^ 2) ∧
    ∀ u, 1 ≤ u → er (Real.exp ((2 * u : ℕ) * pL - (3 * C + 12) * (L : ℝ) ^ 2)) ≤ Z (2 * u) := by
  set N : ℝ := (L : ℝ) ^ 2 with hN
  have N0 : 0 < N := by have : (1 : ℝ) ≤ L := by exact_mod_cast hL
                        positivity
  have CN : 0 < C * N := by positivity
  have E : ∀ x : ℝ, 0 < Real.exp x := Real.exp_pos
  obtain ⟨pL, g21⟩ := G21' (F := Fu) (C := (C + 4) * N) (fun u v hu hv => (S.sub u v hu hv).trans (by linarith))
    (fun n u hn hu => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      obtain ⟨w, A, c1, c2, c3, -⟩ := S.mat u hu
      have r := reflect A (by rw [c2]; exact E _) k
      rw [c2, ← Real.exp_nat_mul, Fintype.card_fin] at r
      have r2 : (w : ℝ) ^ (2 * k + 1) ≤ Real.exp ((2 * k + 1 : ℕ) * (2 * N)) := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) c1 _
      have t0 : 0 < tot A (k + 1) := by
        by_contra h
        have : (w : ℝ) ^ (2 * k + 1) * tot A (k + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
        linarith [E ((2 * (k + 1) : ℕ) * Fu u)]
      have r3 := (r.trans (mul_le_mul_of_nonneg_right r2 t0.le))
      have r4 : tot A (k + 1) ≤ Real.exp (Fu (2 * (k + 1) * u) + C * (k + 1) * N) := by
        have := mul_le_mul_of_nonneg_left (c3 k) (E (C * (k + 1) * N)).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← Real.exp_add, add_comm (C * (k + 1) * N)] at this
      have r5 := r3.trans (mul_le_mul_of_nonneg_left r4 (E _).le)
      rw [← Real.exp_add, Real.exp_le_exp] at r5
      push_cast at r5 ⊢
      have : 0 ≤ (k : ℝ) * N := by positivity
      nlinarith)
  refine ⟨pL, g21, fun u hu => ?_⟩
  obtain ⟨w, A, c1, c2, -, c4⟩ := S.mat u hu
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) c4
  have t := traceTM A
  rw [c2, Fintype.card_fin, ← Real.exp_nat_mul] at t
  have w2 : (w : ℝ) ^ 2 ≤ Real.exp ((2 : ℕ) * (2 * N)) := by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) c1 2
  have t0 : 0 ≤ (Aᵀ * A).trace := by
    by_contra h
    have : (w : ℝ) ^ 2 * (Aᵀ * A).trace ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.1 h).le
    linarith [E ((2 : ℕ) * Fu u)]
  have t1 := t.trans (mul_le_mul_of_nonneg_right w2 t0)
  have f := (g21 u hu).1
  calc _ ≤ Real.exp (-(C * N)) * (Real.exp (-((2 : ℕ) * (2 * N))) * Real.exp ((2 : ℕ) * Fu u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; push_cast; nlinarith
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (E _).le
        have := mul_le_mul_of_nonneg_left t1 (E (-((2 : ℕ) * (2 * N)))).le
        rwa [← mul_assoc (Real.exp _) (Real.exp _) (Aᵀ * A).trace, ← Real.exp_add (-((2 : ℕ) * (2 * N))) ((2 : ℕ) * (2 * N)), neg_add_cancel, Real.exp_zero, one_mul] at this

theorem list_sum_le {Fu : ℕ → ℝ} {p K : ℝ} : ∀ us : List ℕ, (∀ u ∈ us, Fu u ≤ u * p + K) → (us.map Fu).sum ≤ (us.sum : ℕ) * p + us.length * K
  | [], _ => by simp
  | u :: us, h => by
    have a := h u (by simp); have b := list_sum_le us fun v hv => h v (by simp [hv])
    simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith

/-! ## Steps 3 (sum) and 4 -/

/-- (G24) and absorption: `val a0 ≤ Z`. `K` collects the surface terms; `e1`: `L^{3-2γ} ≫ L^{2+σ}, L` -/
theorem steps34 {Fu : ℕ → ℝ} {Z0 p pL ℓ T s2 C c0 K : ℝ} {L J : ℕ} {W : ℝ≥0∞} (S : States Fu Z0 p ℓ T s2 C c0 L J W) (hZ : 0 < Z0) (hK : 0 ≤ K) (hs : (L : ℝ) ^ 2 ≤ s2)
    (g21 : ∀ u, 1 ≤ u → Fu u ≤ u * pL + K * (L : ℝ) ^ 2) (g22 : (J : ℝ) * pL - K * (L : ℝ) ^ 2 ≤ Real.log Z0) (g23 : p * L ^ 2 ≤ pL + K * L)
    (e1 : (C + 9 * K) * s2 ≤ c0 / 2 * T) (e2 : ℓ + 2 ≤ c0 / 2 * T) : W ≤ er Z0 := by
  have key : ∀ a, S.val a * Real.exp (c0 / 2 * S.f a * T) / Z0 ≤ 1 := by
    refine absorb _ S.r S.wf fun a => ?_
    rcases S.step a with ⟨f0, h⟩ | ⟨f1, us, Jm, h1, h2, h3, h4, h⟩ | ⟨ex, w, b, h1, h2, h3, h4, h⟩
    · left; rw [f0]; simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]; rw [div_le_one hZ]; exact h
    · left
      rw [div_le_one hZ]
      refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]; conv_rhs => rw [← Real.exp_log hZ]
      refine Real.exp_le_exp.2 ?_
      have a1 := list_sum_le us fun u hu => g21 u (h2 u hu)
      have f1' : (1 : ℝ) ≤ S.f a := by exact_mod_cast f1
      have l1 : (us.length : ℝ) ≤ 4 * S.f a := by exact_mod_cast h1
      have l3 : ((us.sum : ℕ) : ℝ) + Jm = J := by exact_mod_cast h3
      have l4 : (Jm : ℝ) ≤ 4 * S.f a * L := by exact_mod_cast h4
      have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have KN : 0 ≤ K * (L : ℝ) ^ 2 := by positivity
      have b1 := mul_le_mul_of_nonneg_right l1 KN
      have b2 := mul_le_mul_of_nonneg_right g23 (Nat.cast_nonneg Jm : (0 : ℝ) ≤ Jm)
      have b3 := mul_le_mul_of_nonneg_left l4 (mul_nonneg hK L0)
      have b4 := mul_le_mul_of_nonneg_left hs (mul_nonneg (show 0 ≤ 9 * K by positivity) (by linarith : (0 : ℝ) ≤ S.f a))
      have b5 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ S.f a)
      have b6 : K * (L : ℝ) ^ 2 ≤ S.f a * (K * (L : ℝ) ^ 2) := le_mul_of_one_le_left KN f1'
      have l5 : (J : ℝ) * pL = (us.sum : ℕ) * pL + Jm * pL := by rw [← l3]; ring
      nlinarith
    · right
      refine ⟨ex, w, b, Real.exp ℓ * Real.exp (-(c0 / 2 * T)), fun x hx => ⟨(h1 x hx).1, (h1 x hx).2.1⟩, h2, h3, by positivity, ?_, ?_⟩
      · rw [← Real.exp_add]
        have : Real.exp (ℓ + -(c0 / 2 * T)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
        have h2' : Real.exp (-2) ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]; refine inv_anti₀ (by norm_num) ?_
          have := Real.add_one_le_exp (1 : ℝ)
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
            _ = _ := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      · have e : Real.exp ℓ * Real.exp (-(c0 / 2 * T)) * (S.val b * Real.exp (c0 / 2 * S.f b * T) / Z0) = Real.exp ℓ * S.val b * Real.exp (c0 / 2 * S.f a * T) / Z0 := by
          have : Real.exp (-(c0 / 2 * T)) * Real.exp (c0 / 2 * S.f b * T) = Real.exp (c0 / 2 * S.f a * T) := by
            rw [← Real.exp_add, h4]; congr 1; push_cast; ring
          rw [← this]; ring
        have e' : ∑ x ∈ ex, w x * (S.val x * Real.exp (c0 / 2 * S.f x * T) / Z0) = (∑ x ∈ ex, w x * S.val x) * Real.exp (c0 / 2 * S.f a * T) / Z0 := by
          rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun x hx => by rw [(h1 x hx).2.2]; ring
        rw [e, e', ← add_div, ← add_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hZ.le
  have := key S.a0
  rw [S.root.1] at this
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at this
  rw [div_le_one hZ] at this
  exact S.root.2.trans (ENNReal.ofReal_le_ofReal this)

/-! ## G.10 -/

set_option maxHeartbeats 1000000 in
/-- **Theorem G.10** -/
theorem G10_of (h9 : G_9 rk M) (hr : Rules10 rk M) : G_10L rk M := by
  obtain ⟨C9, hC9, h9⟩ := h9
  intro F hF hτ s₀
  obtain ⟨CK, hCK, t9, h9⟩ := h9 F hF hτ s₀
  obtain ⟨d9, h9⟩ := h9 1 one_pos 0
  obtain ⟨tr, hr⟩ := hr F hF hτ s₀
  have Cp1 := hF.cp
  have g1 := hF.glt; have g0 := hF.gpos
  have σ0 : 0 < F.σ := hF.x.g11.1
  have σg : 50 * F.σ < 1 - 2 * F.γ := hF.x.g11.2.1
  have ξ0 : 0 < F.ξ := (exps9 hF).2.1
  refine ⟨t9.sup tr, fun b1 hb hb0 q c hc => ?_⟩
  obtain ⟨C, hC, c0, hc0, Lr, hr⟩ := hr b1 hb hb0 q c hc
  obtain ⟨C1, hC1e⟩ : ∃ C1, C1 = C := ⟨_, rfl⟩
  have hC1 : 0 < C1 := hC1e ▸ hC
  set K := 3 * C1 + 12 + C9 * F.Cp with hK
  have K0 : 0 < K := by positivity
  -- large `L`
  have ks : F.κs / F.ξ < 1 := by have := hF.g2; have e : 4 * F.κs / F.ξ = 4 * (F.κs / F.ξ) := by ring
                                 have : 0 < F.κs / F.ξ := div_pos (exps9 hF).1 ξ0
                                 linarith
  have e1 := small_pow ks CK (show (0 : ℝ) < 1 / 2 by norm_num)
  have e2 := small_pow (show 2 + F.σ < 3 - 2 * F.γ by linarith) (C + 9 * K) (show 0 < c0 / 2 by positivity)
  have e3 := small_pow (show (1 : ℝ) < 3 - 2 * F.γ by linarith) 3 (show 0 < c0 / 2 by positivity)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 ((e1.and e2).and e3)
  refine ⟨max (max d9 Lr) (max ⌈L1⌉₊ 4), fun ε he μ m L J hL hE hJ J0 hI hS hN hF19 G Fl gk fk => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨l1, l3⟩, l4, l5⟩ := hL
  obtain ⟨⟨a1, a2⟩, a3⟩ := hL1 L ((Nat.le_ceil _).trans (by exact_mod_cast l4))
  rw [Real.rpow_one] at a1 a3
  have L4 : (4 : ℝ) ≤ L := by exact_mod_cast l5
  set q' : Par := { q with ε := ε } with hq'
  set P := prm M F q' μ m with hP
  set Φ := Pref M F q' μ L with hΦ
  obtain ⟨Fu, S, St⟩ := hr ε he.right μ m L J l3 hE hJ J0 hI hS hN hF19
  rw [← hC1e] at S
  obtain ⟨pL, g21, g22⟩ := step1 hC1 (by omega) S
  obtain ⟨St⟩ := St G Fl gk fk
  -- `J = 2u`
  obtain ⟨k, hk⟩ := hJ
  have k1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | h; · omega
                        · exact h
  have u1 : 1 ≤ L * k := Nat.mul_pos (by omega) k1
  have Je : J = 2 * (L * k) := by rw [hk]; ring
  have Z2 := g22 (L * k) u1
  rw [← Je] at Z2
  have ZT : Zper P 0 Fld.zero Φ L J ≠ ⊤ := S.fin J J0
  have Z3 := (ENNReal.ofReal_le_iff_le_toReal ZT).1 Z2
  have Zpos : 0 < (Zper P 0 Fld.zero Φ L J).toReal := (Real.exp_pos _).trans_le Z3
  -- (G23)
  have H9 : Hyp9 rk M F q' s₀ CK μ m L L := ⟨⟨hE, hE, le_rfl, by nlinarith⟩, hI, hS, hN.mono (by linarith)⟩
  have d := (abs_le.1 (h9 q' he.left μ m L L l1 H9).2.2).1
  have zz : Zp M F q' μ m L L 0 = Zper P 0 Fld.zero Φ L L := rfl
  rw [zz] at d
  have ZL : Real.log (Zper P 0 Fld.zero Φ L L).toReal ≤ Fu L + C1 * (L : ℝ) ^ 2 := by
    obtain ⟨j, hj⟩ := hE
    have hj1 : 1 ≤ j := by omega
    have p := g22 j hj1
    rw [show 2 * j = L by omega] at p
    have p2 := (Real.exp_pos _).trans_le ((ENNReal.ofReal_le_iff_le_toReal (S.fin L (by omega))).1 p)
    have o := ENNReal.toReal_mono ENNReal.ofReal_ne_top S.opn
    have eo : (er (Real.exp (Fu L + C1 * (L : ℝ) ^ 2))).toReal = Real.exp (Fu L + C1 * (L : ℝ) ^ 2) := ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [eo] at o
    have := Real.log_le_log p2 o
    rwa [Real.log_exp] at this
  have gL := (g21 L (by omega)).2
  have tv : tvol L L = (L : ℝ) ^ 3 := by unfold tvol; ring
  rw [tv] at d
  have g23 : P.p * (L : ℝ) ^ 2 ≤ pL + K * L := by
    have L0 : (0 : ℝ) < L := by linarith
    have : (P.p * (L : ℝ) ^ 2) * L ≤ (pL + K * L) * L := by
      have e : (P.p * (L : ℝ) ^ 2) * L = P.p * (L : ℝ) ^ 3 := by ring
      rw [e]
      have cp : 0 ≤ C1 * (L : ℝ) ^ 2 := by positivity
      have : (pL + K * L) * L = L * pL + (3 * C1 + 12) * (L : ℝ) ^ 2 + C9 * F.Cp * (L : ℝ) ^ 2 := by rw [hK]; ring
      nlinarith [sq_nonneg (L : ℝ)]
    exact le_of_mul_le_mul_right this L0
  have L2n : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have CC : 0 ≤ C9 * F.Cp := by positivity
  have fin := steps34 (K := K) (pL := pL) St Zpos K0.le
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith))
    (fun u hu => (g21 u hu).2.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) L2n) _))
    (by
      have := Real.log_le_log (Real.exp_pos _) Z3
      rw [Real.log_exp] at this
      refine le_trans ?_ this
      have := mul_le_mul_of_nonneg_right (show 3 * C1 + 12 ≤ K by rw [hK]; linarith) L2n
      linarith)
    g23 a2 (by linarith)
  -- undo the weights
  set X := q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum with hX
  have eZ : er (Zper P 0 Fld.zero Φ L J).toReal = Zper P 0 Fld.zero Φ L J := ENNReal.ofReal_toReal ZT
  rw [eZ] at fin
  have := mul_le_mul_left' fin (er (Real.exp X))
  rwa [← mul_assoc, er_exp_add, add_neg_cancel, Real.exp_zero, show er 1 = 1 from ENNReal.ofReal_one, one_mul] at this

end FHGR
#print axioms FHGR.step1
#print axioms FHGR.G10_of
