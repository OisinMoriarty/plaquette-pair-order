/-
FH.KQ_R13: **Lemma D.13.3 (records with one common phase) from Lemmas D.10.3 and D.11**, target `Rec_13` of FH.K_Net.
Proved here: the choice of the phases (Fubini over shift and history, Markov, union bound over the directions, residues; l. 3320), the removal of the tilt (l. 3284), the lower bound of the tilted mass from (GP), (D2) and convexity when
`a₀` varies in a compact set (l. 3280), measurability of all events (KQ_MsT).
Hypotheses: (GP) (`FH.GP`), (D2) (`D2at`, with the pressure and G.14 hypotheses present in both uses), D.10.3 (`D_10_3O`), D.11 for one placement (`D_11O`), measurability of the torus potential.
`O` is the set of offsets of the lattice of spatial shifts. `O = {0}` is the text ("spatial shifts on the lattice b₀ℤ", l. 3267): then `D_10_3O` IS `FH.D_10_3` (`d103_iff`), and D.13.3 follows for prescribed residues
`o ∈ b₀ℤ²`. `D_13_3` as encoded (used in D.14 with `o` = the phase of a given cube) prescribes ANY `o ∈ ℤ²`: this needs D.10.3 and D.11 for placements on `o₀ + b₀ℤ²`. No axioms, no `sorry`.
-/
import FH.KQ_D2
import FH.K_Net
import FH.DR_Upper
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.K Classical
local notation "er" => ENNReal.ofReal
variable (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (O : Site → Prop) (Ψ : State → ℕ → History → ℝ)
/-- **D.10.3** (l. 3277) with placements on `o₀ + b₀ℤ²`, `O o₀` -/
def D_10_3O (cp C' M₀ : ℝ) (N : ℕ) (u : Fin N → V3_D) : Prop :=
  ∀ εf > 0, ∃ CH : ℝ, ∀ κ > 0, ∃ d₀ : ℝ, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → d₀ ≤ m → ∀ k, ∀ o₀, O o₀ →
    meanPl m (fun y => ZperF S.P (Ψ S) m ((a * M₀) • u k) (ind fun h => ¬ GoodT S.P cp C' M₀ CH a m hs.pos (u k) (y.1 + o₀, y.2) h)) ≤
      ENNReal.ofReal εf * Zper S.P (Ψ S) m ((a * M₀) • u k)
/-- offset 0: the statement of FH.DX_Torus -/
theorem d103_iff {cp C' M₀ : ℝ} {N : ℕ} {u : Fin N → V3_D} : D_10_3O A G14 P₀ c (fun o => o = 0) Ψ cp C' M₀ N u ↔ D_10_3 A G14 P₀ c Ψ cp C' M₀ N u := by
  unfold D_10_3O D_10_3
  simp only [forall_eq, add_zero, Prod.mk.eta]
  rfl
/-- **Lemma D.11** (l. 3288) for one placement `y` and the law without tilt: if the histories that have the properties of D.10.2 and D.10.3 at `y` carry mass `≥ exp(pV - C_H T)`, a record exists at `y`, with a velocity in the same range. -/
def D_11O : Prop := ∀ CH > 0, ∀ cp C' M₀ : ℝ, ∀ u : V3_D, V3_D.sq u = 1 → ∀ κ > 0, ∀ ε > 0, ∃ d₀ : ℝ, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → d₀ ≤ m →
  ∀ o₀, O o₀ → ∀ i < m / b₀, ∀ j < m / b₀, ∀ t : ℝ, 0 ≤ t → t < m →
    lower (S.P.p * (m : ℝ) ^ 3 - CH * (a ^ 2 * (m : ℝ) ^ 3)) (ZperF S.P (Ψ S) m 0 (ind fun h => GoodT S.P cp C' M₀ CH a m hs.pos u ((((b₀ * i : ℕ), (b₀ * j : ℕ)) : Site) + o₀, t) h)) →
    ∃ (v : V3_D) (r : CellRec), r.y = ((((b₀ * i : ℕ), (b₀ * j : ℕ)) : Site) + o₀, t) ∧ (cp * M₀ / 2 ≤ dot3_D u v ∧ Real.sqrt (V3_D.sq v) ≤ C' * M₀) ∧ CellRecOk S CH a ε m hs.pos v r
/-- `D_13_3` for residues `o ∈ O + b₀ℤ²` -/
def D_13_3O (cp C' M₀ : ℝ) (N : ℕ) (u : Fin N → V3_D) : Prop := ∃ CH > 0, ∀ k₀', KOk P₀ c k₀' →
  ∀ κ > 0, ∀ ε > 0, ∃ d₀ : ℝ, ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m → ∀ o : ℤ × ℤ,
  (∃ o₀, O o₀ ∧ (b₀ : ℤ) ∣ o.1 - o₀.1 ∧ (b₀ : ℤ) ∣ o.2 - o₀.2) →
  ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 c.cP ∧ ENNReal.ofReal (4 / 5 * c.cP) ≤ volume Θ ∧
    ∀ θ ∈ Θ, ∃ (v : Fin N → V3_D) (r : Fin N → CellRec), ∀ k,
      (cp * M₀ / 2 ≤ dot3_D (u k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ C' * M₀) ∧
      ((b₀ * qP : ℕ) : ℤ) ∣ (r k).y.1.1 - o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (r k).y.1.2 - o.2 ∧
      (∃ i : ℤ, (r k).y.2 = θ + i * c.cP) ∧ CellRecOk S CH a ε m hs.pos (v k) (r k)
variable {A G14 P₀ c O Ψ}
/-- all offsets: `D_13_3` itself -/
theorem d133_iff {cp C' M₀ : ℝ} {N : ℕ} {u : Fin N → V3_D} : D_13_3O A G14 P₀ c (fun _ => True) cp C' M₀ N u ↔ D_13_3 A G14 P₀ c cp C' M₀ N u := by
  have h : ∀ o : ℤ × ℤ, (∃ o₀ : Site, True ∧ (b₀ : ℤ) ∣ o.1 - o₀.1 ∧ (b₀ : ℤ) ∣ o.2 - o₀.2) ↔ True := fun o => iff_true_intro ⟨o, trivial, by simp, by simp⟩
  unfold D_13_3O D_13_3
  simp only [h, true_imp_iff]
/-! ## auxiliary -/
theorem low_iff {x : ℝ} {Z : ℝ≥0∞} : lower x Z ↔ er (Real.exp x) ≤ Z := by
  unfold lower logZ
  split_ifs with h0 h1
  · simp [h0, Real.exp_pos]
  · simp [h1]
  · have p : 0 < Z.toReal := ENNReal.toReal_pos h0 h1
    rw [EReal.coe_le_coe_iff, Real.le_log_iff_exp_le p, ENNReal.ofReal_le_iff_le_toReal h1]
theorem set10_kk (hk : KOk P₀ c c.k₀) {k κ a D : ℝ} {S : State} {m : ℕ} (h : Set10 A G14 P₀ (c.kk k) S D κ m a) : Set10 A G14 P₀ c S D κ m a := by
  have o := h.ok
  have d := o.d1
  have p := h.prior
  exact ⟨{ same := o.same, exp := o.exp, pot := o.pot, supp := o.supp, mu := o.mu, nu := o.nu, pr := o.pr, eps := o.eps, meas := o.meas, pres := o.pres,
           d1 := { h0pos := d.h0pos, C0pos := d.C0pos, hspos := d.hspos, Cra1 := d.Cra1, Cgen6 := d.Cgen6, h0le := d.h0le, nu := d.nu, hh := d.hh, hB := d.hB, cB := d.cB, BcP := d.BcP, cPb := d.cPb, Bdy := d.Bdy,
                   k0 := by have := hk; unfold KOk at this; rw [o.same.B]; exact this
                   gap := d.gap, sep := d.sep } },
    ⟨p.sides, p.df, p.lam, p.r0, p.e0, p.e1⟩, h.tori, h.dvd, h.pos, h.le, h.amp⟩
theorem good_mono {P : Params} {cp C' M₀ C1 C2 a : ℝ} {m : ℕ} {hm : 0 < m} {u : V3_D} {y : Site × ℝ} {h : THist} (hC : C1 ≤ C2) (g : GoodT P cp C' M₀ C1 a m hm u y h) : GoodT P cp C' M₀ C2 a m hm u y h := by
  obtain ⟨g1, g2, g3⟩ := g
  exact ⟨g1, ⟨g2.trace.trans (mul_le_mul_of_nonneg_right hC (by positivity)), g2.bigbad, g2.badvol, g2.t7, g2.cnt, g2.plane, g2.gap⟩, g3⟩
theorem ind_mono {E F : THist → Prop} (h : ∀ x, E x → F x) {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {b : V3_D} : ZperF P Φ m b (ind E) ≤ ZperF P Φ m b (ind F) := by
  rw [zperF_eq, zperF_eq]
  refine Finset.sum_le_sum fun w _ => ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => mul_le_mul_left' ?_ _
  unfold ind; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h _ h1) h2
  · exact zero_le _
  · exact le_rfl
theorem sq_smul (t : ℝ) (u : V3_D) : V3_D.sq (t • u) = t ^ 2 * V3_D.sq u := by
  unfold V3_D.sq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- the amplitude: `x = m^{-γ'}`, `x² m³ = m^{2+20σ}` -/
theorem amp_sq {σ y : ℝ} (hy : 0 < y) : (y ^ (-((1 - 20 * σ) / 2))) ^ 2 * y ^ 3 = y ^ (2 + 20 * σ) := by
  rw [← Real.rpow_natCast (y ^ _) 2, ← Real.rpow_mul hy.le, ← Real.rpow_natCast y 3, ← Real.rpow_add hy]; congr 1; push_cast; ring
/-- size conditions -/
theorem big {σ : ℝ} (h0 : 0 < σ) (h1 : 50 * σ < 1) (K e : ℝ) (he : 0 < e) : ∀ᶠ y : ℝ in atTop, 1 ≤ y ∧ K * y ^ (2 + σ) < e * y ^ (2 + 20 * σ) ∧ K * y ^ (-((1 - 20 * σ) / 2)) ≤ e ∧ 1 ≤ e * y ^ (2 + 20 * σ) := by
  have t1 := (tendsto_rpow_atTop (show 0 < 19 * σ by linarith)).eventually_gt_atTop (K / e)
  have t2 := ((tendsto_rpow_neg_atTop (show 0 < (1 - 20 * σ) / 2 by linarith)).const_mul K)
  rw [mul_zero] at t2
  have t3 := (tendsto_rpow_atTop (show 0 < 2 + 20 * σ by linarith)).eventually_ge_atTop (1 / e)
  filter_upwards [eventually_ge_atTop 1, t1, t2.eventually_le_const he, t3] with y a1 a2 a3 a4
  have y0 : 0 < y := by linarith
  refine ⟨a1, ?_, a3, by rwa [div_le_iff₀' he] at a4⟩
  rw [show 2 + 20 * σ = (2 + σ) + 19 * σ by ring, Real.rpow_add y0 (2 + σ) (19 * σ)]
  rw [div_lt_iff₀' he] at a2
  have := mul_lt_mul_of_pos_right a2 (Real.rpow_pos_of_pos y0 (2 + σ))
  linarith
/-- the hypotheses of G.14, and `p` is the pressure of the state. `FH.GP` with `G14` alone would be false for predicates that leave the datum `S.P.p` free (`FH.T.U.G14u` does): the conclusion of (GP) contains `p`. -/
def GPr (G14 : State → ℕ → Prop) (c : DConst) : State → ℕ → Prop := fun S m => G14 S m ∧ DR.PriceOk c.str S
/-- C.0 is used only on the tori of D.10, above a fixed threshold. -/
def MeasOn (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → MeasT (Ψ S) m
/-- **(GP) with `a₀` in a compact set** (l. 3280): only the consequence that is used -/
theorem gpU {cper bmax : ℝ} (gp : GP P₀ c Ψ (GPr G14 c) cper) (d2 : D2at A G14 P₀ c Ψ bmax) (hb : 0 ≤ bmax) (hΨ : MeasOn A G14 P₀ c Ψ) {κ ε M₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hM : 0 < M₀) {u : V3_D} (hu : V3_D.sq u = 1) :
    ∃ d₀ : ℝ, ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d₀ ≤ m → lower (S.P.p * (m : ℝ) ^ 3 - ε * (a ^ 2 * (m : ℝ) ^ 3)) (Zper S.P (Ψ S) m ((a * M₀) • u)) := by
  by_contra hcon
  push_neg at hcon
  choose S D m a hs hm hn using fun n : ℕ => hcon n
  obtain ⟨C, m₀, d2⟩ := d2
  obtain ⟨m₁, hΨ⟩ := hΨ
  have E := (hs 0).ok.exp
  have σe : ∀ n, (S n).P.σ = P₀.σ := fun n => (hs n).ok.same.σ
  have σ0 : 0 < P₀.σ := by rw [← σe 0]; exact E.σpos
  have σ1 : 50 * P₀.σ < 1 := by rw [← σe 0]; linarith [E.s1, E.θpos, E.θγ]
  have mt : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => by exact_mod_cast hm n) tendsto_id
  have g := gp.2 S m (fun n => ⟨(hs n).ok.toStateOk, (hs n).dvd, ⟨(hs n).tori _ (hs n).dvd (hs n).pos (hs n).le, (hs n).ok.pres⟩⟩) mt _ (Or.inr rfl) (κ * M₀) (by positivity) u cper gp.1
  have b := (tendsto_natCast_atTop_atTop.comp mt).eventually (big σ0 σ1 |C| (ε * κ ^ 2) (by positivity))
  obtain ⟨n, ⟨g, b1, b2, -⟩, mn⟩ := ((g.and b).and (mt.eventually (eventually_ge_atTop (max m₀ m₁)))).exists
  have hs := hs n
  have hn := hn n
  dsimp only [Function.comp] at b1 b2
  dsimp only at g
  rw [hu, mul_one, sub_self, zero_mul, zero_mul, add_zero] at g
  have am := hs.amp
  unfold γp at am; rw [σe n] at am
  set y : ℝ := (m n : ℝ)
  have y0 : 0 < y := by linarith
  set x := y ^ (-((1 - 20 * P₀.σ) / 2)) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos y0 _
  have a0 : 0 < a n := lt_of_lt_of_le (by positivity) am.1
  set l := κ * x / a n with hl
  have l0 : 0 < l := by positivity
  have l1 : l ≤ 1 := by rw [hl, div_le_one a0]; exact am.1
  have la : l * a n = κ * x := by rw [hl]; field_simp
  have up1 : Zper (S n).P (Ψ (S n)) (m n) ((a n * M₀) • u) ≤ er (Real.exp ((S n).P.p * y ^ 3 - ε * (a n ^ 2 * y ^ 3))) := by
    rw [low_iff, not_le] at hn; exact hn.le
  have up0 := up_iff.1 (d2 (S n) (D n) hs.ok hs.prior hs.tori (m n) (le_of_max_le_left mn) hs.dvd hs.pos hs.le).1
  have cv := zper_cvx (hΨ _ _ _ _ _ hs (le_of_max_le_right mn)) l0.le (show 0 ≤ 1 - l by linarith) (by ring) up1 up0
  rw [show l • (a n * M₀) • u + (1 - l) • (0 : V3_D) = (κ * M₀ * x) • u by rw [smul_zero, add_zero, smul_smul, ← mul_assoc, la]; congr 1; ring] at cv
  have f := DR.lower_le g cv
  rw [σe n] at f
  have e1 : x ^ 2 * y ^ 3 = y ^ (2 + 20 * P₀.σ) := amp_sq y0
  have e2 : κ ^ 2 * (x ^ 2 * y ^ 3) ≤ l * (a n ^ 2 * y ^ 3) := by
    have : l * (a n ^ 2 * y ^ 3) = κ * x * a n * y ^ 3 := by rw [← la]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left am.1 (show 0 ≤ κ * x * y ^ 3 by positivity)
    linarith
  have e3 : (1 - l) * (C * y ^ (2 + P₀.σ)) ≤ |C| * y ^ (2 + P₀.σ) := by
    have p := Real.rpow_nonneg y0.le (2 + P₀.σ)
    calc _ ≤ (1 - l) * (|C| * y ^ (2 + P₀.σ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) p) (by linarith)
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)
  have e4 := mul_le_mul_of_nonneg_left e2 hε.le
  rw [e1] at e4
  linarith
end FH.KQ
#print axioms FH.KQ.gpU
