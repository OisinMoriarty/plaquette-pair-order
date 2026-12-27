/-
FH.DX_OpB: Operation B, (D13) (line 3343 of v19), from Lemma D.12, Lemma D.8′ and one named core, `Core_shellB`: the one-cell shell around the
block, its balanced ports, the root record of a raw shell cell, and the gluing. The core contains no lower bound for a kernel. Here the costs of
the shell cells are computed, with the four exponent comparisons of line 3343.
-/
import FH.DX_Raw
import FH.DX_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- **Core_shellB**. For a box of `n³` mesh cells, `n = 2^k ≥ 4`, with ports at width `m` on its outer faces, and a repeatable cell `r`:
the `(n-2)³` interior cells are the block of D.12 (translated by periods), the at most `6n²` shell cells `W i` have side `m` and at most one
raw face. Ports: "ideal flows `a v_i` times the area, residuals along a tree, round, parity": anchors `≤ C₅a`, `C₅` from `C_H, M_v` only.
For a raw shell cell: a root record `(Rt, rt)` that contains the raw face and has the tests in the form of D.10.3 (`ζ' = 1-14σ`,
`E = d^{-9σ}T`, `T_test = T`), and the sums over its raw tiles. Gluing with loss `E_g m²(1+log m)²`, for a box inside any exterior. -/
def Core_shellB (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ CH Mv : ℝ, ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ K : ℕ, ∃ Eg Csep d₀ : ℝ, 0 ≤ Eg ∧ ∃ ε₁ > 0, ∃ ω > 0,
  ∀ k, 2 ≤ k → k ≤ K → ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record) (ext : Ext), ext.ok Q lam → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
    Q.len = 2 ^ k * m → Q.s = 2 ^ k * m → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1 → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2 →
    (∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) → PortsB Pal S.P a ω k v Q lam →
  ∃ (tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) (M : ℕ) (Sl : Set (Fin M → ℝ)) (N : ℕ) (W Rt : Fin N → Box) (rW : Fin N → (Fin M → ℝ) → Record)
    (rt : Fin N → Record) (I : Fin N → Finset Face) (u : Fin N → Face → ℝ) (h3 : 0 < 2 ^ k - 2),
    (∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) ∧ Sl.Nonempty ∧ N ≤ 6 * (2 ^ k) ^ 2 ∧
    ∑ i, (W i).vol + ((2 : ℝ) ^ k - 2) ^ 3 * (m : ℝ) ^ 3 = Q.vol ∧
    (∀ i, Near (c.kk k₀') (W i) ∧ (W i).s = m ∧ (∀ f ∉ I i, |u i f| ≤ C₅ * a) ∧
      ((I i = ∅ ∧ ∀ t ∈ Sl, Regular Pal S.P (W i) (rW i t) (u i)) ∨
       ((I i).Nonempty ∧ (Rt i).s = m ∧ RootTests S.P 1 (1 * S.P.C₀) (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3))
            (a ^ 2 * (m : ℝ) ^ 3) (Rt i) (rt i) ∧ CondQ S.P (Rt i) (rt i) ∧
          ∀ t ∈ Sl, RawFrom S.P.B (Rt i) (rt i) (W i) (rW i t) (I i) ∧ (rW i t).added = [] ∧ SepStd S.P Csep (Rt i) (rt i) (W i) (rW i t) (I i) ∧
            RawBox Pal S.P S.P.h₀ (W i) (rW i t) (I i) (u i) ∧
            (∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → Bad S.P S.P.h₀ (W i) (rW i t) T → T.width (W i) ≤ (m : ℝ) ^ (1 - 14 * S.P.σ)) ∧
            rawSum S.P S.P.h₀ (W i) (rW i t) (I i) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3) ∧
            badVol S.P S.P.h₀ (W i) (rW i t) (I i) ≤ (m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)))) ∧
    ∀ (y : ℝ) (x : Fin N → ℝ),
      lower y (Zfree S 0 .open_ (blockBox m hs.pos r.y (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) h3)
        (r.block m (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) tt)) →
      (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (y + ∑ i, x i - Eg * ((m : ℝ) ^ 2 * (1 + Real.log m) ^ 2)) (Zfree S 0 ext Q lam)

/-- the exponent comparisons: all errors are `o(T)`, `T ≥ κ² d^{2+20σ}` -/
theorem errB_small {σ κ : ℝ} (hσ : 0 < σ) (hσ1 : 40 * σ ≤ 1) (hκ : 0 < κ) (K' Eg rs : ℝ) (hK : 0 ≤ K') (hE : 0 ≤ Eg) (hrs : 0 ≤ rs) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d T : ℝ, d₀ ≤ d → κ ^ 2 * d ^ (2 + 20 * σ) ≤ T →
      K' * (d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ 2 + d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) +
        (max rs (2 * d ^ (1 - 14 * σ))) * d ^ σ * T / d + d ^ 2 * (1 + Real.log d)) + Eg * (d ^ 2 * (1 + Real.log d) ^ 2) ≤ η * T := by
  have hlog : Tendsto (fun d : ℝ => d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ => (1 + Real.log d) / d ^ (10 * σ)) atTop (𝓝 0) := by
      have h2 := (isLittleO_log_rpow_atTop (show 0 < 10 * σ by linarith)).tendsto_div_nhds_zero
      have h3 : Tendsto (fun d : ℝ => d ^ (-(10 * σ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
      have := h3.add h2
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      rw [Real.rpow_neg hd.le]; ring
    have := h1.pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [div_pow, ← Real.rpow_natCast (d ^ (10 * σ)) 2, ← Real.rpow_mul hd.le, Real.rpow_neg hd.le]
    rw [show 10 * σ * ((2 : ℕ) : ℝ) = 20 * σ by push_cast; ring]; ring
  have hp : ∀ e : ℝ, 0 < e → Tendsto (fun d : ℝ => d ^ (-e)) atTop (𝓝 0) := fun e he => tendsto_rpow_neg_atTop he
  -- total coefficient
  have hall : Tendsto (fun d : ℝ => K' * (2 * (κ⁻¹ ^ 2 * d ^ (-(14 * σ))) + 3 * d ^ (-(3 * σ)) + (rs * d ^ (-(1 - σ)) + 2 * d ^ (-(13 * σ))) +
      κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2)) + Eg * (κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2))) atTop (𝓝 0) := by
    have := ((((((hp (14 * σ) (by linarith)).const_mul (κ⁻¹ ^ 2)).const_mul 2).add ((hp (3 * σ) (by linarith)).const_mul 3)).add
      (((hp (1 - σ) (by linarith)).const_mul rs).add ((hp (13 * σ) (by linarith)).const_mul 2))).add (hlog.const_mul (κ⁻¹ ^ 2))).const_mul K' |>.add
      ((hlog.const_mul (κ⁻¹ ^ 2)).const_mul Eg)
    simpa using this
  obtain ⟨d₁, h1⟩ := eventually_atTop.1 (hall.eventually_le_const hη)
  refine ⟨max d₁ 1, le_max_right _ _, fun d T hd hT => ?_⟩
  have h2 := h1 d ((le_max_left _ _).trans hd)
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  have hd0 : 0 < d := by linarith
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 hT0)
  -- `d² ≤ κ⁻² d^{-20σ} T`
  have base : d ^ 2 ≤ κ⁻¹ ^ 2 * d ^ (-(20 * σ)) * T := by
    calc d ^ 2 = κ⁻¹ ^ 2 * d ^ (-(20 * σ)) * (κ ^ 2 * d ^ (2 + 20 * σ)) := by
          rw [show κ⁻¹ ^ 2 * d ^ (-(20 * σ)) * (κ ^ 2 * d ^ (2 + 20 * σ)) = (κ⁻¹ * κ) ^ 2 * (d ^ (-(20 * σ)) * d ^ (2 + 20 * σ)) by ring,
            inv_mul_cancel₀ hκ.ne', ← Real.rpow_add hd0, show -(20 * σ) + (2 + 20 * σ) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
      _ ≤ _ := by gcongr
  have m1 : ∀ x y : ℝ, d ^ x * d ^ y = d ^ (x + y) := fun x y => (Real.rpow_add hd0 x y).symm
  have mono : ∀ {x y : ℝ}, x ≤ y → d ^ x ≤ d ^ y := fun h => Real.rpow_le_rpow_of_exponent_le hd1 h
  have t1 : d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * d ^ 2) ≤ 2 * (κ⁻¹ ^ 2 * d ^ (-(14 * σ))) * T := by
    have a1 : d ^ (4 * σ) * (1 + d ^ (2 * σ)) ≤ 2 * d ^ (6 * σ) := by
      have b1 := m1 (4 * σ) (2 * σ); rw [show 4 * σ + 2 * σ = 6 * σ by ring] at b1
      have b2 : d ^ (4 * σ) ≤ d ^ (6 * σ) := mono (by linarith)
      rw [mul_add, mul_one, b1]; linarith
    calc _ = d ^ (4 * σ) * (1 + d ^ (2 * σ)) * d ^ 2 := by ring
      _ ≤ 2 * d ^ (6 * σ) * (κ⁻¹ ^ 2 * d ^ (-(20 * σ)) * T) := by gcongr
      _ = 2 * (κ⁻¹ ^ 2 * (d ^ (6 * σ) * d ^ (-(20 * σ)))) * T := by ring
      _ = _ := by rw [m1]; congr 4; ring
  have t2 : d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) ≤ 3 * d ^ (-(3 * σ)) * T := by
    have b1 : d ^ (4 * σ) * d ^ (-(9 * σ)) ≤ d ^ (-(3 * σ)) := by rw [m1]; exact mono (by linarith)
    have b2 : d ^ (4 * σ) * d ^ (2 * σ) * d ^ (-(9 * σ)) = d ^ (-(3 * σ)) := by rw [m1, m1]; congr 1; ring
    calc _ = (2 * (d ^ (4 * σ) * d ^ (-(9 * σ))) + d ^ (4 * σ) * d ^ (2 * σ) * d ^ (-(9 * σ))) * T := by ring
      _ ≤ (2 * d ^ (-(3 * σ)) + d ^ (-(3 * σ))) * T := by rw [b2]; gcongr
      _ = _ := by ring
  have t3 : (max rs (2 * d ^ (1 - 14 * σ))) * d ^ σ * T / d ≤ (rs * d ^ (-(1 - σ)) + 2 * d ^ (-(13 * σ))) * T := by
    have e : d⁻¹ = d ^ (-1 : ℝ) := (Real.rpow_neg_one d).symm
    have b1 : max rs (2 * d ^ (1 - 14 * σ)) ≤ rs + 2 * d ^ (1 - 14 * σ) :=
      max_le (by have : 0 ≤ d ^ (1 - 14 * σ) := by positivity
                 linarith) (by linarith)
    calc _ ≤ (rs + 2 * d ^ (1 - 14 * σ)) * d ^ σ * T / d := by gcongr
      _ = (rs * (d ^ σ * d ^ (-1 : ℝ)) + 2 * (d ^ (1 - 14 * σ) * d ^ σ * d ^ (-1 : ℝ))) * T := by rw [div_eq_mul_inv, e]; ring
      _ = _ := by rw [m1, m1, m1]; congr 3 <;> [skip; congr 1] <;> congr 1 <;> ring
  have hsq : 1 + Real.log d ≤ (1 + Real.log d) ^ 2 := by nlinarith
  have t5 : d ^ 2 * (1 + Real.log d) ^ 2 ≤ κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2) * T := by
    calc _ ≤ κ⁻¹ ^ 2 * d ^ (-(20 * σ)) * T * (1 + Real.log d) ^ 2 := by gcongr
      _ = _ := by ring
  have t4 : d ^ 2 * (1 + Real.log d) ≤ κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2) * T := le_trans (by gcongr) t5
  calc _ ≤ K' * ((2 * (κ⁻¹ ^ 2 * d ^ (-(14 * σ))) * T + 3 * d ^ (-(3 * σ)) * T) + (rs * d ^ (-(1 - σ)) + 2 * d ^ (-(13 * σ))) * T +
        κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2) * T) + Eg * (κ⁻¹ ^ 2 * (d ^ (-(20 * σ)) * (1 + Real.log d) ^ 2) * T) := by
        have : d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ 2 + d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) =
          d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * d ^ 2) + d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) := by ring
        rw [this]; gcongr
    _ = _ := by ring

/-- the final sum, real arithmetic: `n = 2^k ≥ 4` -/
theorem sum_shell {n N CH C₅ C₁ CB L X T p V Vs ε ε' η Err : ℝ} (hn : 4 ≤ n) (hN0 : 0 ≤ N) (hN : N ≤ 6 * n ^ 2) (hCH : 0 ≤ CH) (hC₁ : 0 ≤ C₁)
    (hL : 0 ≤ L) (hX : 0 ≤ X) (hT : 0 ≤ T) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη : 7 * η ≤ ε) (hε' : ε' ≤ ε) (hε'0 : 0 ≤ ε')
    (hCB : CB = CH + 6 * (C₁ + 1) * (2 * C₅ ^ 2 + CH + 2)) (hV : Vs + (n - 2) ^ 3 * V = p) (hErr : Err ≤ η * T) (q : ℝ) :
    q * p - (n ^ 3 * (CB * T + ε * T) + CB * L * (n ^ 2 * (T + X)) + ε * (n ^ 2 * T)) ≤
      (n - 2) ^ 3 * (q * V - (CH + ε') * T) + (q * Vs - N * (L * ((C₁ + 1) * (2 * C₅ ^ 2 + CH + 2) * (T + X)) + η * T)) - Err := by
  set Z := (C₁ + 1) * (2 * C₅ ^ 2 + CH + 2) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h1 : (n - 2) ^ 3 ≤ n ^ 3 := by gcongr <;> linarith
  have h10 : 0 ≤ (n - 2) ^ 3 := pow_nonneg (by linarith) 3
  have hCB' : CB = CH + 6 * Z := by rw [hCB, hZ]; ring
  have hCBH : CH ≤ CB := by linarith
  have e1 : (n - 2) ^ 3 * ((CH + ε') * T) ≤ n ^ 3 * (CB * T + ε * T) := by
    rw [← add_mul]; gcongr
  have e2 : N * (L * (Z * (T + X))) ≤ CB * L * (n ^ 2 * (T + X)) := by
    calc _ ≤ 6 * n ^ 2 * (L * (Z * (T + X))) := by gcongr
      _ = 6 * Z * L * (n ^ 2 * (T + X)) := by ring
      _ ≤ _ := by gcongr; linarith
  have e3 : N * (η * T) + Err ≤ ε * (n ^ 2 * T) := by
    have : 1 ≤ n ^ 2 := by nlinarith
    calc _ ≤ 6 * n ^ 2 * (η * T) + n ^ 2 * (η * T) := by
          have : η * T ≤ n ^ 2 * (η * T) := le_mul_of_one_le_left (by positivity) this
          gcongr; linarith
      _ = 7 * η * (n ^ 2 * T) := by ring
      _ ≤ _ := by gcongr
  rw [← hV]
  nlinarith

theorem CellRecOk.mono {S : State} {CH a ε ε' : ℝ} {m : ℕ} {hm : 0 < m} {v : V3_D} {r : CellRec} (h : CellRecOk S CH a ε m hm v r)
    (he : ε ≤ ε') : CellRecOk S CH a ε' m hm v r where
  geo := h.geo
  disj := h.disj
  short := h.short.trans (by gcongr)
  d9 := fun t ht t' ht' => le_trans (by rw [EReal.coe_le_coe_iff]; gcongr) (h.d9 t ht t' ht')
  bounds := h.bounds
  sect := h.sect

set_option maxHeartbeats 4000000 in
/-- **Operation B from D.12, D.8′ and `Core_shellB`.** -/
theorem OpB_of_citations (h8 : D_8'_19 P₀ c Pal) (h12 : ∀ k₀', KOk P₀ c k₀' → D_12 A G14 P₀ (c.kk k₀')) (hcore : Core_shellB A G14 P₀ c Pal) :
    OpB A G14 P₀ c Pal := by
  classical
  obtain ⟨cH, hcH, C₁, Cρ, h8⟩ := h8.at
  intro CH₀ Mv
  obtain ⟨C₅, hC₅, hcore⟩ := hcore CH₀ Mv
  set CH := max CH₀ 0 with hCH
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCH1 : CH₀ ≤ CH := le_max_left _ _
  set Ct := |C₁| + |Cρ| with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  refine ⟨CH + 6 * (Ct + 1) * (2 * C₅ ^ 2 + CH + 2), by positivity, fun k₀' hk κ hκ ε hε K => ?_⟩
  -- without a state there is nothing to prove
  by_cases hex : ∃ S, SOk P₀ (c.kk k₀') S
  swap
  · exact ⟨0, 1, one_pos, 1, one_pos, fun k _ _ S D m a hs => absurd ⟨S, hs.ok⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  have hσ : 0 < P₀.σ := by rw [← hS₀.same.σ]; exact hS₀.exp.σpos
  have hσ1 : 40 * P₀.σ ≤ 1 := by
    rw [← hS₀.same.σ]; linarith [hS₀.exp.s1, hS₀.exp.θγ, hS₀.exp.θpos, hS₀.exp.σpos]
  obtain ⟨Eg, Csep, d₁, hEg, ε₁, hε₁, ω, hω, hcore⟩ := hcore k₀' hk κ hκ K
  obtain ⟨d₂, ε₂, hε₂, h12⟩ := h12 k₀' hk CH₀ κ hκ ε hε
  set rs : ℝ := 2 * P₀.B with hrs
  obtain ⟨K', L₀, hK', hraw⟩ := raw_cell19 hcH (h8 k₀' hk) rs Csep le_rfl
  obtain ⟨d₃, hd₃, hsm1⟩ := errB_small hσ hσ1 hκ K' 0 rs hK' le_rfl (by positivity) (show 0 < ε / 7 by positivity)
  obtain ⟨d₄, hd₄, hsm2⟩ := errB_small hσ hσ1 hκ 0 Eg rs le_rfl hEg (by positivity) (show 0 < ε / 7 by positivity)
  -- anchors
  set hb : ℝ := min cH (c.hstar / (2 * max c.Cra 1)) with hhb
  have hm1 : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhst : 0 < c.hstar := hS₀.d1.hspos
  have hhb0 : 0 < hb := lt_min hcH (by positivity)
  have hhb1 : hb ≤ c.hstar := (min_le_right _ _).trans (div_le_self hhst.le (by linarith [le_max_right c.Cra 1]))
  obtain ⟨d₅, hd₅⟩ : ∃ d₅ : ℝ, ∀ d ≥ d₅, C₅ * (κ⁻¹ * d ^ (-((1 - 20 * P₀.σ) / 2))) ≤ hb := by
    have : Tendsto (fun d : ℝ => C₅ * (κ⁻¹ * d ^ (-((1 - 20 * P₀.σ) / 2)))) atTop (𝓝 (C₅ * (κ⁻¹ * 0))) :=
      ((tendsto_rpow_neg_atTop (by linarith)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at this
    exact eventually_atTop.1 (this.eventually_le_const hhb0)
  refine ⟨max d₁ (max d₂ (max d₃ (max d₄ (max d₅ (max L₀ rs))))), min ε₁ ε₂, lt_min hε₁ hε₂, ω, hω, ?_⟩
  intro k hk2 hkK S D m a hs hdm qP hcP hdvd v r hr hv Q lam L ext hext hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports hL hrat
  simp only [max_le_iff] at hdm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hdm
  obtain ⟨tt, M, Sl, N, W, Rt, rW, rt, I, u, h3, htt, hne, hN, hvol, hcell, hglue⟩ := hcore k hk2 hkK S D m a hs m1 qP hcP hdvd v r
    (hr.mono (min_le_left _ _)) hv Q lam ext hext hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports
  have hok := hs.ok
  have hsame := hok.same
  have eσ : S.P.σ = P₀.σ := hsame.σ
  rw [← eσ] at hsm1 hsm2 hσ hσ1 hd₅
  have hmR : (1 : ℝ) ≤ m := hd₃.trans m3
  have hm0 : (0 : ℝ) < m := by linarith
  set T := a ^ 2 * (m : ℝ) ^ 3 with hT
  set X := (m : ℝ) ^ (2 + 20 * S.P.σ) with hX
  have ha1 := hs.amp.1
  have ha2 := hs.amp.2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have hT0 : 0 ≤ T := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hTX : κ ^ 2 * (m : ℝ) ^ (2 + 20 * S.P.σ) ≤ T := by
    have e : (m : ℝ) ^ (2 + 20 * S.P.σ) = ((m : ℝ) ^ (-(γp S.P))) ^ 2 * (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-(γp S.P))) 2, ← Real.rpow_mul hm0.le, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]
      congr 1; unfold γp; push_cast; ring
    rw [e, hT, ← mul_assoc, ← mul_pow]; gcongr
  have hJ : C₅ * a ≤ hb := by
    refine le_trans ?_ (hd₅ m m5)
    unfold γp at ha2; gcongr
  have hJ0 : 0 ≤ C₅ * a := by positivity
  have hsmall1 := hsm1 m T m3 hTX
  have hsmall2 := hsm2 m T m4 hTX
  rw [zero_mul, add_zero] at hsmall1
  rw [zero_mul, zero_add] at hsmall2
  have hB : (S.P.B : ℝ) ≤ m := by
    rw [hsame.B]; have : (0 : ℝ) ≤ P₀.B := by positivity
    linarith
  have hn4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk2
  have hmQ : (m : ℝ) < Q.s := by rw [hQs]; nlinarith
  have hsq : (m : ℝ) ^ 2 ≤ X := by
    rw [hX, ← Real.rpow_natCast (m : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by push_cast; linarith)
  set Z := (Ct + 1) * (2 * C₅ ^ 2 + CH + 2) with hZ
  -- costs of the shell cells
  have hx : ∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e →
      lower (S.P.p * (W i).vol - (L * (Z * (T + X)) + ε / 7 * T)) (Zfree S 0 e (W i) (rW i t)) := by
    intro t ht i e he
    obtain ⟨w1, w2, w3, w4⟩ := hcell i
    rcases w4 with ⟨hI, hreg⟩ | ⟨hI, r1, r2, r3, r4⟩
    · have h := hrat (W i) (rW i t) (u i) (C₅ * a) e w1 (by rw [w2]; exact hB) (by rw [w2]; exact hmQ) he (hreg t ht)
        (fun f => w3 f (by rw [hI]; simp)) (hJ.trans hhb1)
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff]
      have e1 : Wc S.P (W i).s (C₅ * a) = C₅ ^ 2 * T + X := by unfold Wc; rw [w2, hT, hX]; ring
      rw [e1]
      have : C₅ ^ 2 * T + X ≤ Z * (T + X) := by
        have z1 : C₅ ^ 2 + 1 ≤ Z := by
          rw [hZ]; nlinarith [mul_nonneg hCt0 (show 0 ≤ 2 * C₅ ^ 2 + CH + 2 by positivity), sq_nonneg C₅]
        calc _ ≤ (C₅ ^ 2 + 1) * (T + X) := by nlinarith [mul_nonneg (sq_nonneg C₅) hX0]
          _ ≤ _ := by gcongr
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ L by linarith)
      have : 0 ≤ ε / 7 * T := by positivity
      linarith
    · obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := r4 t ht
      have hTp : 0 < T := by positivity
      have h := hraw S L (by linarith) hok.toMOk S.P.h₀ 1 (Rt i) (W i) (rt i) (rW i t) (I i) (u i) (C₅ * a) (C₅ * a) (C₅ * a)
        (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * T) T e hok.d1.h0pos (by linarith [hok.d1.h0pos]) le_rfl (by norm_num)
        (by rw [r1]; exact m6) (by rw [w2, r1])
        (fun Q' lam' v' J' e' b1 b2 b3 b4 b5 b6 b7 => hrat Q' lam' v' J' e' b1 b2 (by rw [w2] at b3; linarith) b4 b5 b6 b7)
        w1 (by rw [w2]; exact m7) he hI (Or.inr rfl) hTp (by positivity) r2 q1 r3
        (by rw [q2]; intro a ha; simp at ha) (by rw [show S.P.h₀ = S.P.h₀ from rfl]; exact q3.slotsOk) (by rw [r1]; exact q5) q4 w3 hJ0 hJ
        (fun f hf _ => w3 f hf) (fun f hf _ => w3 f hf)
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff, r1, w2]
      have z2 : K' * ((m : ℝ) ^ (4 * S.P.σ) * ((1 + (m : ℝ) ^ (2 * S.P.σ)) * ((m : ℝ) ^ 2 + badVol S.P S.P.h₀ (W i) (rW i t) (I i)) +
            (m : ℝ) ^ (-(9 * S.P.σ)) * T) + (max rs (2 * (m : ℝ) ^ (1 - 14 * S.P.σ))) * (m : ℝ) ^ S.P.σ * T / m +
            (m : ℝ) ^ 2 * (1 + Real.log m)) ≤ ε / 7 * T := by
        refine le_trans ?_ hsmall1
        gcongr
      have z1 : (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 + rawSum S.P S.P.h₀ (W i) (rW i t) (I i) + X ≤
          (2 * C₅ ^ 2 + CH + 2) * (T + X) := by
        have y1 : rawSum S.P S.P.h₀ (W i) (rW i t) (I i) ≤ CH * T := q6.trans (by gcongr)
        have y2 : (C₅ * a) ^ 2 * (m : ℝ) ^ 3 = C₅ ^ 2 * T := by rw [hT]; ring
        rw [y2]
        have y3 : 0 ≤ (2 * C₅ ^ 2 + CH) * X := by positivity
        nlinarith
      have z3 : L * Ct * ((C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 +
          rawSum S.P S.P.h₀ (W i) (rW i t) (I i) + X) ≤ L * (Z * (T + X)) := by
        calc _ ≤ L * Ct * ((2 * C₅ ^ 2 + CH + 2) * (T + X)) := by gcongr
          _ ≤ L * (Ct + 1) * ((2 * C₅ ^ 2 + CH + 2) * (T + X)) := by gcongr; linarith
          _ = _ := by rw [hZ]; ring
      linarith
  have hblock := h12 S D m a hs m2 v r (hr.mono (min_le_right _ _)) (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) h3 h3 h3 tt htt
  have hfin := hglue _ _ hblock hx
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnc : (((2 ^ k - 2) * (2 ^ k - 2) * (2 ^ k - 2) : ℕ) : ℝ) = ((2 : ℝ) ^ k - 2) ^ 3 := by
    have : 2 ≤ 2 ^ k := by omega
    push_cast [Nat.cast_sub this]; ring
  have key := sum_shell (n := 2 ^ k) (N := N) (CH := CH) (C₅ := C₅) (C₁ := Ct) (L := L) (X := X) (T := T) (p := Q.vol) (V := (m : ℝ) ^ 3)
    (Vs := ∑ i, (W i).vol) (ε := ε) (ε' := ε) (η := ε / 7) hn4 (by positivity) (by exact_mod_cast hN) hCH0 hCt0 (by linarith) hX0 hT0 hε.le
    (by positivity) (by linarith) le_rfl hε.le rfl hvol hsmall2 S.P.p
  rw [hnc]
  have hb1 : ((2 : ℝ) ^ k - 2) ^ 3 * (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * T) ≤ ((2 : ℝ) ^ k - 2) ^ 3 * (S.P.p * (m : ℝ) ^ 3 - (CH₀ + ε) * T) := by
    have : 0 ≤ ((2 : ℝ) ^ k - 2) ^ 3 := pow_nonneg (by linarith) 3
    gcongr
  unfold errB
  push_cast
  simp only [← hT, ← hX]
  linarith

#print axioms errB_small
#print axioms OpB_of_citations
end FH
