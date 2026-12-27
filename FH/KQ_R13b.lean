/-
FH.KQ_R13b: **D.13.3 from (GP), (D2), D.10.3, D.11** (`d133_of`), hence `Rec_13` (`rec13_of`) and `D_10_13` (`d1013`). See FH.KQ_R13 for the hypotheses. No axioms, no `sorry`.
-/
import FH.KQ_R13
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.K Classical
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {O : Site → Prop} {Ψ : State → ℕ → History → ℝ}
theorem goodEv {P : Params} {cp C' M₀ CH a : ℝ} {m : ℕ} (hm : 0 < m) (u : V3_D) (y : Site × ℝ) : EvMeas (GoodT P cp C' M₀ CH a m hm u y) := fun w n ev => by
  have h := good_ms m hm y.1 w ev P cp C' M₀ CH a u
  exact (measurable_const.prodMk measurable_id : Measurable fun ts : Fin n → ℝ => ((y.2, ts) : ZT n)) h
set_option maxHeartbeats 1600000 in
/-- one placement that is good with half the tilted mass gives the mass without tilt -/
theorem half_mass {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} (hm : 0 < m) (hΦ : MeasT Φ m) {cp C' M₀ CH a : ℝ} (ha : 0 < a) (hM : 0 < M₀) {u : V3_D} (hu : V3_D.sq u = 1) {y : Site × ℝ} {X : ℝ}
    (fin : Zper P Φ m ((a * M₀) • u) ≠ ⊤) (lo : er (Real.exp X) ≤ Zper P Φ m ((a * M₀) • u))
    (bad : ZperF P Φ m ((a * M₀) • u) (ind fun h => ¬ GoodT P cp C' M₀ CH a m hm u y h) ≤ Zper P Φ m ((a * M₀) • u) / 2) :
    er (Real.exp (X - Real.log 2 - C' * M₀ ^ 2 * (a ^ 2 * (m : ℝ) ^ 3))) ≤ ZperF P Φ m 0 (ind (GoodT P cp C' M₀ CH a m hm u y)) := by
  set Z := Zper P Φ m ((a * M₀) • u) with hZ
  have sp := zper_split (P := P) hΦ ((a * M₀) • u) (goodEv (P := P) (cp := cp) (C' := C') (M₀ := M₀) (CH := CH) (a := a) hm u y)
  have h1 : Z / 2 ≤ ZperF P Φ m ((a * M₀) • u) (ind (GoodT P cp C' M₀ CH a m hm u y)) := by
    have hf : Z / 2 ≠ ⊤ := ENNReal.div_ne_top fin (by norm_num)
    refine (ENNReal.add_le_add_iff_right hf).1 ?_
    rw [ENNReal.add_halves]
    exact sp.le.trans (add_le_add_left bad _)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := untilt (P := P) (Ψ := Φ) (m := m) ((a * M₀) • u) (E := GoodT P cp C' M₀ CH a m hm u y) (C := C' * M₀ ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)) fun x hx => by
    have g := hx.1.2
    have d : dot3_D u (velT P a m x) ≤ C' * M₀ := by
      have := dot_le u (velT P a m x)
      rw [hu, Real.sqrt_one, one_mul] at this
      exact (le_abs_self _).trans (this.trans g)
    have e : dot3_D ((a * M₀) • u) (curT P m x) = a * M₀ * (a * (m : ℝ) ^ 3) * dot3_D u (velT P a m x) := by
      unfold dot3_D velT; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e]
    calc _ ≤ a * M₀ * (a * (m : ℝ) ^ 3) * (C' * M₀) := mul_le_mul_of_nonneg_left d (by positivity)
      _ = _ := by ring
  have h3 : er (Real.exp X / 2) ≤ Z / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simpa using ENNReal.div_le_div_right lo 2
  have h4 := h3.trans (h1.trans h2)
  generalize C' * M₀ ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) = G at h4 ⊢
  have h5 := mul_le_mul_left' h4 (er (Real.exp (-G)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h5
  refine le_trans (le_of_eq ?_) h5
  rw [show X - Real.log 2 - G = -G + (X - Real.log 2) by ring, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num)]
/-- the bad phases of one direction, from D.10.3 -/
theorem bad_ph {F : ℕ → ℕ → ℝ → ℝ≥0∞} (hF : ∀ i j, Measurable (F i j)) {q M : ℕ} (hM : 0 < M) {r1 r2 : ℕ} (h1 : r1 < q) (h2 : r2 < q) {cc : ℝ} (hc : 0 < cc) {Z : ℝ≥0∞} (Z0 : Z ≠ 0) (Zt : Z ≠ ⊤) {e : ℝ} (he : 0 ≤ e)
    (h : (∑ i ∈ Finset.range (q * M), ∑ j ∈ Finset.range (q * M), ∫⁻ t in Set.Ico (0 : ℝ) (M * cc), F i j t) / er (((q * M : ℕ) : ℝ) ^ 2 * (M * cc)) ≤ er e * Z) :
    volume ({θ | ∀ i < M, ∀ j < M, ∀ l < M, Z / 2 < F (r1 + q * i) (r2 + q * j) (θ + l * cc)} ∩ Set.Ico 0 cc) ≤ er (2 * e * q ^ 2 * cc) := by
  have p := (phases hF (M := M) h1 h2 hc (Z / 2)).2
  have q0 : 0 < q := by omega
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have pp : 0 < ((q * M : ℕ) : ℝ) ^ 2 * (M * cc) := by push_cast; positivity
  rw [ENNReal.div_le_iff (by simpa using pp) ENNReal.ofReal_ne_top] at h
  have k := p.trans h
  set v := volume ({θ | ∀ i < M, ∀ j < M, ∀ l < M, Z / 2 < F (r1 + q * i) (r2 + q * j) (θ + l * cc)} ∩ Set.Ico 0 cc)
  have k1 : Z * (er ((M : ℝ) ^ 3 / 2) * v) ≤ Z * er (e * (((q * M : ℕ) : ℝ) ^ 2 * (M * cc))) := by
    rw [ENNReal.ofReal_mul he]
    refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow M0.le, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    simp only [ENNReal.ofReal_ofNat]; ring
  have k2 := (ENNReal.mul_le_mul_left Z0 Zt).1 k1
  have k3 := mul_le_mul_left' k2 (er (2 / (M : ℝ) ^ 3))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at k3
  rw [show 2 / (M : ℝ) ^ 3 * ((M : ℝ) ^ 3 / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul] at k3
  refine k3.trans (le_of_eq ?_)
  congr 1; push_cast; field_simp
set_option maxHeartbeats 1600000 in
/-- **Lemma D.13.3** for residues in `O + b₀ℤ²` -/
theorem d133_of {cper bmax : ℝ} (hk : KOk P₀ c c.k₀) (gp : GP P₀ c Ψ (GPr G14 c) cper) (d2 : D2at A G14 P₀ c Ψ bmax) (hb : 0 < bmax) (hΨ : MeasOn A G14 P₀ c Ψ) (d11 : D_11O A G14 P₀ c O Ψ)
    {cp C' M₀ : ℝ} (hM : 0 < M₀) {N : ℕ} {u : Fin N → V3_D} (hu : ∀ k, V3_D.sq (u k) = 1) (d103 : D_10_3O A G14 P₀ c O Ψ cp C' M₀ N u) : D_13_3O A G14 P₀ c O cp C' M₀ N u := by
  set εf : ℝ := 1 / (10 * (N + 1) * (c.cP ^ 2 + 1)) with hεf
  have εf0 : 0 < εf := by positivity
  obtain ⟨C1, d103⟩ := d103 εf εf0
  set CH := max C1 (|C'| * M₀ ^ 2 + 2) with hCH
  have CH0 : 0 < CH := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨CH, CH0, fun k₀' _ κ hκ ε hε => ?_⟩
  obtain ⟨da, d103⟩ := d103 κ hκ
  choose dg gU using fun k => gpU (ε := 1) gp d2 hb.le hΨ hκ one_pos hM (hu k)
  choose de d11 using fun k => d11 CH CH0 cp C' M₀ (u k) (hu k) κ hκ ε hε
  obtain ⟨Dg, hDg⟩ := Set.finite_range dg |>.bddAbove
  obtain ⟨De, hDe⟩ := Set.finite_range de |>.bddAbove
  obtain ⟨_, m₀, d2⟩ := d2
  obtain ⟨m₁, hΨ⟩ := hΨ
  -- size
  by_cases hex : ∃ S D κ m a, Set10 A G14 P₀ c S D κ m a
  swap
  · exact ⟨0, fun S D m a hs => absurd ⟨S, D, κ, m, a, set10_kk hk hs⟩ hex⟩
  have σ01 : 0 < P₀.σ ∧ 50 * P₀.σ < 1 := by
    obtain ⟨S, D, κ, m, a, hs⟩ := hex
    have E := hs.ok.exp
    rw [← hs.ok.same.σ]
    exact ⟨E.σpos, by linarith [E.s1, E.θpos, E.θγ]⟩
  obtain ⟨d3, h3⟩ := eventually_atTop.1 (big σ01.1 σ01.2 (κ⁻¹ * M₀) bmax hb)
  obtain ⟨d4, h4⟩ := eventually_atTop.1 (big σ01.1 σ01.2 0 (κ ^ 2) (by positivity))
  refine ⟨max da (max Dg (max De (max d3 (max d4 (max (m₀ : ℝ) m₁))))), fun S D m a hs0 hm qP hqP hdv o ho => ?_⟩
  have hs := set10_kk hk hs0
  simp only [max_le_iff] at hm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  have m6n : m₀ ≤ m := by exact_mod_cast m6
  have hΨ := hΨ _ _ _ _ _ hs (by exact_mod_cast m7)
  have h3 := h3 _ m4
  have h4 := h4 _ m5
  have σe : S.P.σ = P₀.σ := hs.ok.same.σ
  have am := hs.amp
  unfold γp at am; rw [σe] at am
  set y : ℝ := (m : ℝ) with hy
  have y0 : 0 < y := by linarith [h3.1]
  set x := y ^ (-((1 - 20 * P₀.σ) / 2)) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos y0 _
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) am.1
  have T1 : 1 ≤ a ^ 2 * y ^ 3 := by
    refine h4.2.2.2.trans ?_
    rw [← amp_sq y0, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) am.1 2) (by positivity)
  set Z := fun k => Zper S.P (Ψ S) m ((a * M₀) • u k) with hZ
  have Zl : ∀ k, er (Real.exp (S.P.p * y ^ 3 - 1 * (a ^ 2 * y ^ 3))) ≤ Z k := fun k => low_iff.1 (gU k S D m a hs ((hDg ⟨k, rfl⟩).trans m2))
  have Z0 : ∀ k, Z k ≠ 0 := fun k h => by
    have := Zl k; rw [h] at this; simp at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  have Zt : ∀ k, Z k ≠ ⊤ := fun k => by
    refine (d2 S D hs.ok hs.prior hs.tori m m6n hs.dvd hs.pos hs.le).2 ((a * M₀) • u k) ?_
    rw [sq_smul, hu, mul_one, Real.sqrt_sq (by positivity)]
    calc a * M₀ ≤ κ⁻¹ * x * M₀ := mul_le_mul_of_nonneg_right am.2 hM.le
      _ = κ⁻¹ * M₀ * x := by ring
      _ ≤ bmax := h3.2.2.1
  -- the lattice
  obtain ⟨M, hMm⟩ := hdv
  have b0 : 0 < b₀ := by norm_num [b₀]
  have qp := hqP.1
  have M0 : 0 < M := Nat.pos_of_ne_zero fun h => by have := hs.pos; rw [hMm, h] at this; simp at this
  have md : m / b₀ = qP * M := by rw [hMm, mul_assoc]; exact Nat.mul_div_cancel_left _ b0
  have cPe : c.cP = b₀ * qP := hqP.2
  have cP0 : 0 < c.cP := by rw [cPe]; exact mul_pos (by exact_mod_cast b0) (by exact_mod_cast qp)
  have ym : y = M * c.cP := by rw [hy, hMm, cPe]; push_cast; ring
  obtain ⟨o₀, ho₀, ⟨e1, he1⟩, ⟨e2, he2⟩⟩ := ho
  have qz : (0 : ℤ) < qP := by exact_mod_cast qp
  set r1 := (e1 % qP).toNat with hr1
  set r2 := (e2 % qP).toNat with hr2
  have r1e : (r1 : ℤ) = e1 % qP := Int.toNat_of_nonneg (Int.emod_nonneg _ qz.ne')
  have r2e : (r2 : ℤ) = e2 % qP := Int.toNat_of_nonneg (Int.emod_nonneg _ qz.ne')
  have r1l : r1 < qP := by have := Int.emod_lt_of_pos e1 qz; omega
  have r2l : r2 < qP := by have := Int.emod_lt_of_pos e2 qz; omega
  set F : Fin N → ℕ → ℕ → ℝ → ℝ≥0∞ := fun k i j t => ZperF S.P (Ψ S) m ((a * M₀) • u k) (ind fun h => ¬ GoodT S.P cp C' M₀ C1 a m hs.pos (u k) ((((b₀ * i : ℕ), (b₀ * j : ℕ)) : Site) + o₀, t) h) with hF
  have mF : ∀ k i j, Measurable (F k i j) := fun k i j => zperF_meas hΨ _ (F := fun t h => ¬ GoodT S.P cp C' M₀ C1 a m hs.pos (u k) ((((b₀ * i : ℕ), (b₀ * j : ℕ)) : Site) + o₀, t) h) fun w n ev =>
    (good_ms m hs.pos _ w ev S.P cp C' M₀ C1 a (u k)).compl
  set B : Fin N → Set ℝ := fun k => {θ | ∀ i < M, ∀ j < M, ∀ l < M, Z k / 2 < F k (r1 + qP * i) (r2 + qP * j) (θ + l * c.cP)} with hB
  have mB : ∀ k, MeasurableSet (B k) := fun k => (phases (mF k) r1l r2l cP0 _).1
  have vB : ∀ k, volume (B k ∩ Set.Ico 0 c.cP) ≤ er (2 * εf * qP ^ 2 * c.cP) := fun k => by
    refine bad_ph (mF k) M0 r1l r2l cP0 (Z0 k) (Zt k) εf0.le ?_
    have := d103 S D m a hs m1 k o₀ ho₀
    unfold meanPl at this
    rw [md] at this
    rw [← ym]
    exact this
  have qc : (qP : ℝ) ≤ c.cP := by
    rw [cPe]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast b0)
  have small : (N : ℝ) * (2 * εf * qP ^ 2 * c.cP) ≤ 1 / 5 * c.cP := by
    have q2 : (qP : ℝ) ^ 2 ≤ c.cP ^ 2 + 1 := by nlinarith [show (0 : ℝ) ≤ qP from Nat.cast_nonneg _]
    have : (N : ℝ) * (2 * εf * (qP : ℝ) ^ 2) ≤ 1 / 5 := by
      rw [hεf, show (N : ℝ) * (2 * (1 / (10 * (N + 1) * (c.cP ^ 2 + 1))) * (qP : ℝ) ^ 2) = (N * (qP : ℝ) ^ 2) / (5 * ((N + 1) * (c.cP ^ 2 + 1))) by field_simp; ring, div_le_iff₀ (by positivity)]
      have : (N : ℝ) * (qP : ℝ) ^ 2 ≤ (N + 1) * (c.cP ^ 2 + 1) := mul_le_mul (by linarith) q2 (by positivity) (by positivity)
      linarith
    calc _ = (N : ℝ) * (2 * εf * (qP : ℝ) ^ 2) * c.cP := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this cP0.le
  refine ⟨Set.Ico 0 c.cP \ ⋃ k, (B k ∩ Set.Ico 0 c.cP), measurableSet_Ico.diff (.iUnion fun k => (mB k).inter measurableSet_Ico), Set.diff_subset, ?_, fun θ hθ => ?_⟩
  · have u1 : volume (⋃ k, (B k ∩ Set.Ico 0 c.cP)) ≤ er (1 / 5 * c.cP) := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun k _ => vB k).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal small
    refine le_trans ?_ (le_measure_diff)
    rw [Real.volume_Ico, sub_zero]
    refine le_trans ?_ (tsub_le_tsub_left u1 _)
    rw [← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have key : ∀ k, ∃ (v : V3_D) (r : CellRec), (cp * M₀ / 2 ≤ dot3_D (u k) v ∧ Real.sqrt (V3_D.sq v) ≤ C' * M₀) ∧
        ((b₀ * qP : ℕ) : ℤ) ∣ r.y.1.1 - o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ r.y.1.2 - o.2 ∧ (∃ i : ℤ, r.y.2 = θ + i * c.cP) ∧ CellRecOk S CH a ε m hs.pos v r := fun k => by
      have nb : θ ∉ B k := fun h => hθ.2 (Set.mem_iUnion.2 ⟨k, h, hθ.1⟩)
      simp only [hB, Set.mem_setOf_eq] at nb
      push_neg at nb
      obtain ⟨i, hi, j, hj, l, hl, hle⟩ := nb
      have il : r1 + qP * i < m / b₀ := by
        rw [md]; calc r1 + qP * i < qP + qP * i := by omega
          _ = qP * (i + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      have jl : r2 + qP * j < m / b₀ := by
        rw [md]; calc r2 + qP * j < qP + qP * j := by omega
          _ = qP * (j + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hj
      have t0 : 0 ≤ θ + l * c.cP := add_nonneg hθ.1.1 (by positivity)
      have t1 : θ + l * c.cP < m := by
        rw [← hy, ym]
        have : ((l : ℝ) + 1) * c.cP ≤ M * c.cP := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) cP0.le
        linarith [hθ.1.2]
      have hm := half_mass hs.pos hΨ a0 hM (hu k) (Zt k) (Zl k) hle
      have lo : lower (S.P.p * (m : ℝ) ^ 3 - CH * (a ^ 2 * (m : ℝ) ^ 3)) (ZperF S.P (Ψ S) m 0 (ind fun h => GoodT S.P cp C' M₀ CH a m hs.pos (u k) ((((b₀ * (r1 + qP * i) : ℕ), (b₀ * (r2 + qP * j) : ℕ)) : Site) + o₀, θ + l * c.cP) h)) := by
        rw [low_iff]
        refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hm.trans (ind_mono fun h g => good_mono (le_max_left _ _) g))
        have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have c1 : (|C'| * M₀ ^ 2 + 2) * (a ^ 2 * y ^ 3) ≤ CH * (a ^ 2 * y ^ 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have c2 : C' * M₀ ^ 2 * (a ^ 2 * y ^ 3) ≤ |C'| * M₀ ^ 2 * (a ^ 2 * y ^ 3) := by gcongr; exact le_abs_self C'
        rw [← hy]
        linarith
      obtain ⟨v, r, ry, hv, hr⟩ := d11 k S D m a hs ((hDe ⟨k, rfl⟩).trans m3) o₀ ho₀ _ il _ jl _ t0 t1 lo
      refine ⟨v, r, hv, ?_, ?_, ⟨l, by rw [ry]; push_cast; ring⟩, hr⟩
      · rw [ry]
        refine ⟨-(e1 / qP) + i, ?_⟩
        have := Int.emod_add_mul_ediv e1 qP
        simp only [Prod.fst_add]; push_cast; rw [r1e]
        have h : o.1 = o₀.1 + b₀ * e1 := by linarith
        rw [h]; linear_combination (b₀ : ℤ) * this
      · rw [ry]
        refine ⟨-(e2 / qP) + j, ?_⟩
        have := Int.emod_add_mul_ediv e2 qP
        simp only [Prod.snd_add]; push_cast; rw [r2e]
        have h : o.2 = o₀.2 + b₀ * e2 := by linarith
        rw [h]; linear_combination (b₀ : ℤ) * this
    choose v r h using key
    exact ⟨v, r, h⟩
/-- **the inputs of D.13.3** -/
structure In13 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) (cper bmax : ℝ) : Prop where
  /-- l. 3075: `k₀ ≥ 4B + 4c_P` -/
  k0 : KOk P₀ c c.k₀
  /-- (GP), for states whose datum `p` is the pressure -/
  gp : GP P₀ c Ψ (GPr G14 c) cper
  /-- (D2) -/
  d2 : D2at A G14 P₀ c Ψ bmax
  bpos : 0 < bmax
  /-- C.0 -/
  meas : MeasOn A G14 P₀ c Ψ
  /-- D.10.3, constants in the order of D.10.2: `c_per, C'` before `M₀` -/
  d103 : ∃ cp > 0, ∃ C' M₁ : ℝ, ∀ M₀ ≥ M₁, 0 < M₀ → ∀ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) → D_10_3O A G14 P₀ c O Ψ cp C' M₀ N u
  /-- D.11 -/
  d11 : D_11O A G14 P₀ c O Ψ
/-- residues in `O + b₀ℤ²`; `O = {0}`: hypotheses exactly as in the text -/
theorem rec13O {cper bmax : ℝ} (I : In13 A G14 P₀ c O Ψ cper bmax) :
    ∃ cp > 0, ∃ C' M₁ : ℝ, ∀ M₀ ≥ M₁, 0 < M₀ → ∀ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) → D_13_3O A G14 P₀ c O cp C' M₀ N u := by
  obtain ⟨cp, h0, C', M₁, h⟩ := I.d103
  exact ⟨cp, h0, C', M₁, fun M₀ h1 h2 N u hu => d133_of I.k0 I.gp I.d2 I.bpos I.meas I.d11 h2 hu (h M₀ h1 h2 N u hu)⟩
/-- **`Rec_13`** -/
theorem rec13_of {cper bmax : ℝ} (I : In13 A G14 P₀ c (fun _ => True) Ψ cper bmax) : FH.K.Rec_13 A G14 P₀ c := by
  obtain ⟨cp, h0, C', M₁, h⟩ := rec13O I
  exact ⟨cp, h0, C', M₁, fun M₀ h1 h2 N u hu => d133_iff.1 (h M₀ h1 h2 N u hu)⟩
/-- **`D_10_13`** -/
theorem d1013 {cper bmax : ℝ} (I : In13 A G14 P₀ c (fun _ => True) Ψ cper bmax) : D_10_13 A G14 P₀ c := FH.K.d1013_of (rec13_of I)
end FH.KQ
#print axioms FH.KQ.rec13O
#print axioms FH.KQ.rec13_of
#print axioms FH.KQ.d1013
