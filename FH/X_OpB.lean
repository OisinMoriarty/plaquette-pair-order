/-
FH.X_OpB: Operation B, (D13), from the corrected Lemma D.8′; `Core_shellB` corrected. The proof is that of FH.DX_OpB.
No axioms, no `sorry`.
-/
import FH.X_Raw
import FH.DX_OpB
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- R3: the rounding convention (down) of the cut box `FH.cutBox` of the repeatable cell and of the block `FH.blockBox` -/
def CutConv (Q : Box) : Prop := Q.ph.up1 = false ∧ Q.ph.up2 = false
/-- R3: `FH.OpB` for a cube with the rounding convention of the cut box. The shell cells have one grid each; it must be the grid of the raw face (the cut box) and that of the ports
on the outer face (the cube), so the two conventions must agree. In D.14 the pure cubes are new boxes and get this convention (`Core_fill14`). -/
def OpB (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∀ CH Mv : ℝ, ∃ CB > 0, ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ ε > 0, ∀ K : ℕ,
  ∃ d₀ : ℝ, ∃ ε₁ > 0, ∃ ω > 0, ∀ k, 2 ≤ k → k ≤ K →
  ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record) (L : ℝ) (ext : Ext), CutConv Q → ext.ok Q lam → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
    Q.len = 2 ^ k * m → Q.s = 2 ^ k * m → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1 → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2 →
    (∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) → PortsB Pal S.P a ω k v Q lam → 1 ≤ L → DR.RatioBelowv (c.kk k₀') Pal S L Q.s →
    lower (S.P.p * Q.vol - errB S.P CB L a ε (2 ^ k) m) (Zfree S 0 ext Q lam)

/-- **Core_shellB**, corrected (R3: `CutConv Q`; in `SepC` the outer face, opposite to the raw one, keeps its given data): `SepC` for the raw shell cells instead of `SepStd`. For a box of `n³` mesh cells, `n = 2^k ≥ 4`, with ports at width `m` on its outer faces, and a repeatable cell `r`:
the `(n-2)³` interior cells are the block of D.12 (translated by periods), the at most `6n²` shell cells `W i` have side `m` and at most one
raw face. Ports: "ideal flows `a v_i` times the area, residuals along a tree, round, parity": anchors `≤ C₅a`, `C₅` from `C_H, M_v` only.
For a raw shell cell: a root record `(Rt, rt)` that contains the raw face and has the tests in the form of D.10.3 (`ζ' = 1-14σ`,
`E = d^{-9σ}T`, `T_test = T`), and the sums over its raw tiles. Gluing with loss `E_g m²(1+log m)²`, for a box inside any exterior. -/
def Core_shellB (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ CH Mv : ℝ, ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ K : ℕ, ∃ Eg Csep d₀ : ℝ, 0 ≤ Eg ∧ ∃ ε₁ > 0, ∃ ω > 0,
  ∀ k, 2 ≤ k → k ≤ K → ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record) (ext : Ext), CutConv Q → ext.ok Q lam → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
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
          ∀ t ∈ Sl, RawFrom S.P.B (Rt i) (rt i) (W i) (rW i t) (I i) ∧ (rW i t).added = [] ∧ SepC Pal S.P Csep (Rt i) (rt i) (W i) (rW i t) (I i) ∧
            RawBox Pal S.P S.P.h₀ (W i) (rW i t) (I i) (u i) ∧
            (∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → Bad S.P S.P.h₀ (W i) (rW i t) T → T.width (W i) ≤ (m : ℝ) ^ (1 - 14 * S.P.σ)) ∧
            rawSum S.P S.P.h₀ (W i) (rW i t) (I i) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3) ∧
            badVol S.P S.P.h₀ (W i) (rW i t) (I i) ≤ (m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)))) ∧
    ∀ (y : ℝ) (x : Fin N → ℝ),
      lower y (Zfree S 0 .open_ (blockBox m hs.pos r.y (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) h3)
        (r.block m (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) tt)) →
      (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (y + ∑ i, x i - Eg * ((m : ℝ) ^ 2 * (1 + Real.log m) ^ 2)) (Zfree S 0 ext Q lam)

set_option maxHeartbeats 4000000 in
/-- **Operation B from D.12, D.8′ and `Core_shellB`.** -/
theorem OpB_of_citations (h8 : D_8'_c P₀ c Pal) (h12 : ∀ k₀', KOk P₀ c k₀' → D_12 A G14 P₀ (c.kk k₀')) (hcore : Core_shellB A G14 P₀ c Pal) :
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
  obtain ⟨K', L₀, hK', hraw⟩ := raw_cellC hcH (h8 k₀' hk) rs Csep le_rfl
  obtain ⟨d₃, hd₃, hsm1⟩ := errB_small hσ hσ1 hκ K' 0 rs hK' le_rfl (by positivity) (show 0 < ε / 7 by positivity)
  obtain ⟨d₄, hd₄, hsm2⟩ := errB_small hσ hσ1 hκ 0 Eg rs le_rfl hEg (by positivity) (show 0 < ε / 7 by positivity)
  obtain ⟨d₆, -, hd₆⟩ := pow_small (show 1 - 14 * P₀.σ < 1 by linarith) 3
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
  refine ⟨max d₁ (max d₂ (max d₃ (max d₄ (max d₅ (max L₀ (max (rs + 1) d₆)))))), min ε₁ ε₂, lt_min hε₁ hε₂, ω, hω, ?_⟩
  intro k hk2 hkK S D m a hs hdm qP hcP hdvd v r hr hv Q lam L ext hcv hext hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports hL hrat
  simp only [max_le_iff] at hdm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7', m8⟩ := hdm
  have m7 : rs ≤ m := by linarith
  obtain ⟨tt, M, Sl, N, W, Rt, rW, rt, I, u, h3, htt, hne, hN, hvol, hcell, hglue⟩ := hcore k hk2 hkK S D m a hs m1 qP hcP hdvd v r
    (hr.mono (min_le_left _ _)) hv Q lam ext hcv hext hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports
  have hok := hs.ok
  have hsame := hok.same
  have eσ : S.P.σ = P₀.σ := hsame.σ
  rw [← eσ] at hsm1 hsm2 hσ hσ1 hd₅ hd₆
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
        (by rw [q2]; intro a ha; simp at ha) ⟨by rw [w2]; linarith, by rw [r1, w2]; exact hd₆ m m8, q3⟩ (by rw [r1]; exact q5) q4 w3 hJ0 hJ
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


#print axioms OpB_of_citations
end FH.X
