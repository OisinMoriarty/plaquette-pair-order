/-
FH.DT_Gain. The fixed-amplitude GP bound gives a positive gain uniform
over compact ranges of amplitudes in D.10. A subsequence is used to
choose a single tilt before applying GP. Its pressure lower bound is
compared to the larger varying tilt by convexity.
-/
import FH.DT_D11
import FH.DT_D2
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

/-- On a subsequence, the amplitude is between a fixed positive multiple of the reference scale and four times that multiple. -/
theorem amp_sub {κ : ℝ} (hκ : 0 < κ) {a x : ℕ → ℝ} (x0 : ∀ n, 0 < x n)
    (h : ∀ n, κ * x n ≤ a n ∧ a n ≤ κ⁻¹ * x n) :
    ∃ l > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      l * x (φ n) ≤ a (φ n) ∧ a (φ n) ≤ 4 * (l * x (φ n)) := by
  have h' : ∀ n, a n / x n ∈ Set.Icc κ κ⁻¹ := fun n =>
    ⟨(le_div_iff₀ (x0 n)).2 (h n).1,(div_le_iff₀ (x0 n)).2 (h n).2⟩
  obtain ⟨L,hL,φ,hs,ht⟩ := isCompact_Icc.tendsto_subseq h'
  have L0 := hκ.trans_le hL.1
  refine ⟨L/2,by positivity,φ,hs,?_⟩
  filter_upwards [ht.eventually (Icc_mem_nhds (show L/2 < L by linarith) (show L < 2*L by linarith))] with n hn
  refine ⟨(le_div_iff₀ (x0 _)).1 hn.1,?_⟩
  have := (div_le_iff₀ (x0 (φ n))).1 hn.2
  linarith

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

theorem sig10 {S : State} {D κ a : ℝ} {m : ℕ} (h : Set10 A G14 P₀ c S D κ m a) : 0 < P₀.σ ∧ 50 * P₀.σ < 1 := by
  have E := h.ok.exp
  rw [← h.ok.same.σ]; exact ⟨E.σpos,by linarith [E.s1,E.θpos,E.θγ]⟩

theorem gain_ineq {a l M cp x p e : ℝ} (l0 : 0 < l) (a1 : l ≤ a) (a2 : a ≤ 4*l)
    (M0 : 0 < M) (cp0 : 0 < cp) (x0 : 0 < x)
    (err : |e| < cp / 4 * (l * M) ^ 2 * x ^ 3)
    (h : p + (cp - cp / 4) * (l * M) ^ 2 * x ^ 3 ≤
      l / a * (p + cp / 8 * M ^ 2 * (a ^ 2 * x ^ 3)) + (1 - l / a) * (p + e)) : False := by
  have a0 := l0.trans_le a1
  have c1 : (1 - l / a) * e ≤ |e| := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.2 ((div_le_one a0).2 a1))).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [div_pos l0 a0])
  have c2 : l / a * (cp / 8 * M ^ 2 * (a ^ 2 * x ^ 3)) ≤ cp / 2 * (l * M) ^ 2 * x ^ 3 := by
    calc
      _ = cp / 8 * l * M ^ 2 * x ^ 3 * a := by field_simp
      _ ≤ cp / 8 * l * M ^ 2 * x ^ 3 * (4*l) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- Uniform positive gain on the tilted law in D.10.2. -/
theorem gp_gain {cper : ℝ} (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ)
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M) {u : V3_D} (hu : V3_D.sq u = 1) :
    ∃ d₀ : ℝ, ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d₀ ≤ m →
      lower (S.P.p * (m : ℝ) ^ 3 + cper / 8 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3))
        (Zper S.P (Ψ S) m ((a * M) • u)) := by
  by_contra hn
  push_neg at hn
  choose S D m a hs hm hf using fun n : ℕ => hn n
  obtain ⟨C₃,C,m₀,d⟩ := d2
  obtain ⟨m₁,me⟩ := ms
  obtain ⟨sig0,sig1⟩ := sig10 (hs 0)
  have cp := gp.1
  have mt : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => by exact_mod_cast hm n) tendsto_id
  let x : ℕ → ℝ := fun n => (m n : ℝ) ^ (-((1 - 20 * P₀.σ) / 2))
  have x0 : ∀ n, 0 < x n := fun n => Real.rpow_pos_of_pos (by exact_mod_cast (hs n).pos) _
  have am : ∀ n, κ * x n ≤ a n ∧ a n ≤ κ⁻¹ * x n := fun n => by
    have h := (hs n).amp
    unfold γp at h; rw [(hs n).ok.same.σ] at h; exact h
  obtain ⟨l,l0,φ,hφ,aph⟩ := amp_sub hκ x0 am
  have G := gp.2 S m (fun n => ⟨(hs n).ok.toStateOk,(hs n).dvd,(hs n).tori _ (hs n).dvd (hs n).pos (hs n).le,(hs n).ok.pres⟩) mt _ (Or.inr rfl) (l * M) (by positivity) u (cper/4) (by positivity)
  have F := (tendsto_natCast_atTop_atTop.comp mt).eventually (big sig0 sig1 |C| (cper / 4 * (l * M) ^ 2) (by positivity))
  obtain ⟨i,⟨hp,hq⟩,g,⟨_,he,_⟩,mn⟩ := (aph.and (hφ.tendsto_atTop.eventually
    (G.and (F.and (mt.eventually (eventually_ge_atTop (max m₀ m₁))))))).exists
  set n := φ i
  have H := hs n
  have a0 := lt_of_lt_of_le (show 0 < l * x n from mul_pos l0 (x0 n)) hp
  let α := l * x n / a n
  have α0 : 0 < α := div_pos (mul_pos l0 (x0 n)) a0
  have α1 : α ≤ 1 := (div_le_one a0).2 hp
  have w0 := up_iff.1 (d (S n) (D n) H.ok H.prior H.tori (m n) (le_of_max_le_left mn) H.dvd H.pos H.le 0
    (by simp [V3_D.sq,rad]; constructor <;> positivity))
  rw [show V3_D.sq (0 : V3_D) = 0 by simp [V3_D.sq],mul_zero,zero_mul,add_zero,H.ok.same.σ] at w0
  have w1 := (not_le.1 (fun h => hf n (low_iff.2 h))).le
  have cv := zper_cvx (me _ _ _ _ _ H (le_of_max_le_right mn)) α0.le (show 0 ≤ 1 - α by linarith) (by ring) w1 w0
  rw [show α • (a n * M) • u + (1 - α) • (0 : V3_D) = (l * x n * M) • u by
    rw [smul_zero,add_zero,smul_smul]; congr 1; unfold α; field_simp] at cv
  change lower (_ + (_ * V3_D.sq u - _) * (l * M * x n) ^ 2 * (m n : ℝ) ^ 3) _ at g
  rw [hu,mul_one,show l * M * x n = l * x n * M by ring] at g
  have y0 : (0 : ℝ) < m n := by exact_mod_cast H.pos
  have e : |C * (m n : ℝ) ^ (2 + P₀.σ)| < cper / 4 * (l * x n * M) ^ 2 * (m n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m n : ℝ) ^ (2 + P₀.σ))]
    refine lt_of_lt_of_eq he ?_
    change _ * (m n : ℝ) ^ (2 + 20 * P₀.σ) = _
    rw [← amp_sq y0]
    unfold x; ring
  exact gain_ineq (mul_pos l0 (x0 n)) hp hq hM cp y0 e (DR.lower_le g cv)
end FH.DT
#print axioms FH.DT.gp_gain
