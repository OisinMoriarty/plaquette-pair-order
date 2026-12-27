/-
FH.DX_OpA2: `OpA_of_citations : D_8A → Core_split8 → OpA_19`. See DX_OpA.
-/
import FH.DX_OpA
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}

theorem one_log_sq {q : ℝ} (h : 1 ≤ q) : 0 ≤ Real.log q ∧ 1 + Real.log q ≤ 3 * Real.sqrt q ∧ (1 + Real.log q) ^ 2 ≤ 9 * q := by
  have h0 : 0 < q := by linarith
  have h1 : Real.log q ≤ q ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div h0.le (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have h2 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 h
  have h3 := Real.log_nonneg h
  have h4 : 1 + Real.log q ≤ 3 * Real.sqrt q := by linarith
  refine ⟨h3, h4, ?_⟩
  calc _ ≤ (3 * Real.sqrt q) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt h0.le]; norm_num

set_option maxHeartbeats 1500000 in
/-- one child of Operation A: raw data on `I` with the bounds of `InhPorts`, standard faces with anchors `≤ Ha`; all terminals
have side `≤ r_*` -/
theorem child_A {C₁ Cρ k rs CB CT : ℝ} (hk : 0 < c.hstar) (hrs : 2 * (P₀.B : ℝ) ≤ rs) (hrs1 : 1 ≤ rs)
    {S : State} (hS : MOk P₀ (c.kk k) S) {W : Box} {lamW : Record} {I : Finset Face} {v : Face → ℝ} {Ha a Cm L : ℝ} {ext : Ext}
    (h8 : ∃ R : RawDec, RawDecOk Pal S.P (c.kk k) S.P.h₀ rs C₁ Cρ W lamW I v Ha Ha Ha R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
        lower (-CT * (1 + Real.log W.s)) (Zfree S 0 e (R.T i) (R.recT i t)))
    (hW : (S.P.B : ℝ) ≤ W.s) (hHa0 : 0 ≤ Ha) (hHa : Ha ≤ c.hstar / (2 * max c.Cra 1)) (hL : 0 ≤ L)
    (hgood : ∀ T ∈ allTiles S.P.B W, T.f ∈ I → rs / 2 ≤ T.width W → ¬ Bad S.P S.P.h₀ W lamW T)
    (hflux : ∀ T ∈ allTiles S.P.B W, T.f ∈ I → |flux S.P W lamW T| ≤
      a * T.width W ^ 2 + Cm * (1 + T.width W * Real.log (2 + T.width W)))
    (hrat : P5At (c.kk k) Pal L S W.s) :
    lower (S.P.p * W.vol - L * ((|C₁| + |Cρ|) * (2 * Ha ^ 2 * W.s ^ 3 + W.s ^ 2 + (24 * a ^ 2 * W.s ^ 3 + 4000 * Cm ^ 2 * W.s ^ 2) +
        W.s ^ (2 + 20 * S.P.σ))) -
      (|C₁| * (2 * |c.Mp| * rs ^ 3 + |CT|) + |CB| + |C₁|) * (W.s ^ 2 * (1 + Real.log W.s))) (Zfree S 0 ext W lamW) := by
  classical
  obtain ⟨R, hR, hG, hT⟩ := h8
  have hd := hS.d1
  have hB0 : 0 < S.P.B := by obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hB1 : (1 : ℝ) ≤ S.P.B := by exact_mod_cast hB0
  have hW1 : 1 ≤ W.s := hB1.trans hW
  have hlog := Real.log_nonneg hW1
  -- all terminals have side `≤ rs`
  have hTs : ∀ i, (R.T i).s ≤ rs := by
    intro i
    by_contra hlt
    push_neg at hlt
    obtain ⟨bad, hb1, -⟩ := hR.c1
    obtain ⟨g1, g2, g3, g4⟩ := hb1 i hlt
    exact hgood _ g1 g2 (by rw [g4]; linarith) g3
  have hanch : c.Cra * (Ha + S.P.h₀ + ((S.P.B : ℝ) ^ 2)⁻¹) ≤ c.hstar := by
    refine anchors_ok (c := c.kk k) hd (by linarith [hd.h0pos]) ?_
    have h1 := hHa
    have hC1 : 1 ≤ c.Cra := hd.Cra1
    rw [max_eq_left hC1, le_div_iff₀ (by linarith)] at h1
    show c.Cra * Ha ≤ c.hstar / 2
    linarith
  obtain ⟨vis, hvis, hvis2, J, hJ, hJsum⟩ := hR.b
  set J' : Fin R.nU → ℝ := fun i => min (J i) c.hstar with hJ'
  have hvJ : ∀ i f, |R.vU i f| ≤ J' i := fun i f => le_min (hJ i f) ((hR.a i f).trans hanch)
  have hJ0 : ∀ i, 0 ≤ J' i := fun i => (abs_nonneg _).trans (hvJ i .tlo)
  have hglue := hG (fun i => S.P.p * (R.U i).vol - L * Wc S.P (R.U i).s (J' i)) (fun _ => -CT * (1 + Real.log W.s)) fun t ht =>
    ⟨fun i e he => hrat (R.U i) (R.recU i t) (R.vU i) (J' i) e (hR.reg i).1 (hR.reg i).2.1
        (hR.reg i).2.2.1 he ((hR.reg i).2.2.2 t ht) (hvJ i) (min_le_right _ _),
      fun i e he => hT t ht i e he⟩
  refine le_trans ?_ hglue
  rw [EReal.coe_le_coe_iff]
  have hvs : ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W ≤ 24 * a ^ 2 * W.s ^ 3 + 4000 * Cm ^ 2 * W.s ^ 2 := by
    have hw : ∀ T ∈ allTiles S.P.B W, 0 < T.width W := fun T hT => by linarith [width_ge hB0 hW hT]
    refine le_trans (Finset.sum_le_sum fun T hT => ?_)
      ((Finset.sum_le_sum_of_subset_of_nonneg hvis fun T hT _ => ?_).trans (visited_A hB0 hW (a := a) (Cm := Cm)))
    · have := hw T (hvis hT)
      have := hflux T (hvis hT) (hvis2 T hT).1
      rw [← sq_abs (flux _ _ _ _)]
      gcongr
    · have := hw T hT
      positivity
  have hvs0 : 0 ≤ ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W := Finset.sum_nonneg fun T hT => by
    have : 0 < T.width W := by linarith [width_ge hB0 hW (hvis hT)]
    positivity
  have hUs : ∀ i, 0 ≤ (R.U i).s := fun i => by linarith [(hR.reg i).2.1]
  set E := 2 * Ha ^ 2 * W.s ^ 3 + W.s ^ 2 + (24 * a ^ 2 * W.s ^ 3 + 4000 * Cm ^ 2 * W.s ^ 2) with hE
  have hW0 : 0 ≤ W.s := by linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have h1 : ∑ i, J' i ^ 2 * (R.U i).s ^ 3 ≤ |C₁| * E := by
    calc _ ≤ ∑ i, J i ^ 2 * (R.U i).s ^ 3 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hJ0 i
          have := hUs i
          have : J' i ≤ J i := min_le_left _ _
          gcongr
      _ ≤ _ := hJsum
      _ ≤ |C₁| * (Ha ^ 2 * W.s ^ 3 + Ha ^ 2 * W.s ^ 3 + W.s ^ 2 + ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by gcongr; rw [hE]; linarith
  have h2 : ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) ≤ |Cρ| * W.s ^ (2 + 20 * S.P.σ) :=
    hR.b2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hG0 : 0 ≤ W.s ^ (2 + 20 * S.P.σ) := by positivity
  have hcard : (R.nT : ℝ) ≤ |C₁| * W.s ^ 2 := by
    have := hR.c2
    rw [Finset.filter_true_of_mem fun i _ => hTs i, Finset.card_univ, Fintype.card_fin] at this
    refine this.trans ?_
    have : (W.s / rs) ^ 2 ≤ W.s ^ 2 := by gcongr; exact div_le_self hW0 hrs1
    calc C₁ * (W.s / rs) ^ 2 ≤ |C₁| * (W.s / rs) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by gcongr
  have hvolT : 0 ≤ ∑ i, (R.T i).vol ∧ ∑ i, (R.T i).vol ≤ |C₁| * W.s ^ 2 * (2 * rs ^ 3) := by
    refine ⟨Finset.sum_nonneg fun i _ => (near_vol hd (hR.termNear i).1 (hR.termNear i).2.1).1, ?_⟩
    refine (Finset.sum_le_card_nsmul _ _ (2 * rs ^ 3) fun i _ => ?_).trans ?_
    · refine (near_vol hd (hR.termNear i).1 (hR.termNear i).2.1).2.trans ?_
      have : 0 ≤ (R.T i).s := by linarith [(hR.termNear i).2.1]
      have := hTs i
      gcongr
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have : 0 ≤ rs := by linarith
      gcongr
  have h3 : S.P.p * ∑ i, (R.T i).vol ≤ |c.Mp| * (|C₁| * W.s ^ 2 * (2 * rs ^ 3)) := by
    have hp : S.P.p ≤ |c.Mp| := (le_abs_self _).trans (hS.pr.trans (le_abs_self _))
    calc _ ≤ |c.Mp| * ∑ i, (R.T i).vol := mul_le_mul_of_nonneg_right hp hvolT.1
      _ ≤ _ := by gcongr; exact hvolT.2
  have h4 : ∑ _i : Fin R.nT, (-CT * (1 + Real.log W.s)) ≥ -(|C₁| * W.s ^ 2 * (|CT| * (1 + Real.log W.s))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : CT * (1 + Real.log W.s) ≤ |CT| * (1 + Real.log W.s) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h5 : (R.nT : ℝ) * (CT * (1 + Real.log W.s)) ≤ |C₁| * W.s ^ 2 * (|CT| * (1 + Real.log W.s)) := by
      calc _ ≤ (R.nT : ℝ) * (|CT| * (1 + Real.log W.s)) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  have h5 : (CB + C₁ * S.P.ε₀) * W.s ^ 2 * Real.log W.s ≤ (|CB| + |C₁|) * (W.s ^ 2 * (1 + Real.log W.s)) := by
    have a1 : CB + C₁ * S.P.ε₀ ≤ |CB| + |C₁| := by
      have b1 := hS.eps
      have b2 := hS.pot.small
      have : C₁ * S.P.ε₀ ≤ |C₁| * 1 := by
        calc C₁ * S.P.ε₀ ≤ |C₁| * S.P.ε₀ := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
      linarith [le_abs_self CB]
    calc (CB + C₁ * S.P.ε₀) * W.s ^ 2 * Real.log W.s = (CB + C₁ * S.P.ε₀) * (W.s ^ 2 * Real.log W.s) := by ring
      _ ≤ (|CB| + |C₁|) * (W.s ^ 2 * Real.log W.s) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have hx : ∑ i, (S.P.p * (R.U i).vol - L * Wc S.P (R.U i).s (J' i)) =
      S.P.p * W.vol - S.P.p * ∑ i, (R.T i).vol - L * ∑ i, J' i ^ 2 * (R.U i).s ^ 3 - L * ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) := by
    have e' : ∑ i, (R.U i).vol = W.vol - ∑ i, (R.T i).vol := by linarith [hR.volume]
    unfold Wc
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, e']; ring
  rw [hx]
  have k1 : L * ∑ i, J' i ^ 2 * (R.U i).s ^ 3 + L * ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) ≤
      L * ((|C₁| + |Cρ|) * (E + W.s ^ (2 + 20 * S.P.σ))) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hL
    nlinarith [mul_nonneg (abs_nonneg C₁) hG0, mul_nonneg (abs_nonneg Cρ) hE0]
  have k2 : |c.Mp| * (|C₁| * W.s ^ 2 * (2 * rs ^ 3)) ≤ |C₁| * (2 * |c.Mp| * rs ^ 3) * (W.s ^ 2 * (1 + Real.log W.s)) := by
    have hr3 : 0 ≤ rs ^ 3 := by have : 0 ≤ rs := by linarith
                                positivity
    have h0 : 0 ≤ |C₁| * (2 * |c.Mp| * rs ^ 3) * W.s ^ 2 := by positivity
    nlinarith [mul_nonneg h0 hlog]
  have e : (|C₁| * (2 * |c.Mp| * rs ^ 3 + |CT|) + |CB| + |C₁|) * (W.s ^ 2 * (1 + Real.log W.s)) =
      |C₁| * (2 * |c.Mp| * rs ^ 3) * (W.s ^ 2 * (1 + Real.log W.s)) + |C₁| * W.s ^ 2 * (|CT| * (1 + Real.log W.s)) +
      (|CB| + |C₁|) * (W.s ^ 2 * (1 + Real.log W.s)) := by ring
  rw [e]
  linarith

/-- the accounting of Operation A -/
theorem arith_A {q a C₅ Cm Cm' K0 O1 Eg L pv g G Ha : ℝ} (hqq : 2 ≤ q) (hL : 1 ≤ L) (hK00 : 0 ≤ K0) (hO10 : 0 ≤ O1)
    (hHa : Ha = C₅ * a + Cm' * (1 + Real.log q) / q) (hG : 0 ≤ G) (a1 : g ≤ G) :
    pv - ((8 * K0 * (4 * C₅ ^ 2 + 24) + 1) * L * (a ^ 2 * q ^ 3 + G + (36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2) * q ^ 2) +
      (8 * O1 + Eg) * (q ^ 2 * (1 + Real.log q) ^ 2)) ≤
    pv - 8 * (L * (K0 * (2 * Ha ^ 2 * (q / 2) ^ 3 + (q / 2) ^ 2 + (24 * a ^ 2 * (q / 2) ^ 3 + 4000 * Cm ^ 2 * (q / 2) ^ 2) + g))) -
      8 * (O1 * ((q / 2) ^ 2 * (1 + Real.log (q / 2)))) - Eg * (q ^ 2 * (1 + Real.log q) ^ 2) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨l0, l1, l2⟩ := one_log_sq (show 1 ≤ q by linarith)
  have a2 : Ha ^ 2 * (q / 2) ^ 3 ≤ 2 * C₅ ^ 2 * a ^ 2 * q ^ 3 + 18 * Cm' ^ 2 * q ^ 2 := by
    have h1 : Ha ^ 2 ≤ 2 * (C₅ * a) ^ 2 + 2 * (Cm' * (1 + Real.log q) / q) ^ 2 := by
      rw [hHa]; nlinarith [sq_nonneg (C₅ * a - Cm' * (1 + Real.log q) / q)]
    have h2 : (Cm' * (1 + Real.log q) / q) ^ 2 * q ^ 3 ≤ 9 * Cm' ^ 2 * q ^ 2 := by
      have : (Cm' * (1 + Real.log q) / q) ^ 2 * q ^ 3 = Cm' ^ 2 * (1 + Real.log q) ^ 2 * q := by field_simp
      rw [this]
      calc _ ≤ Cm' ^ 2 * (9 * q) * q := by gcongr
        _ = _ := by ring
    have h3 : (q / 2) ^ 3 ≤ q ^ 3 := by gcongr; linarith
    calc _ ≤ (2 * (C₅ * a) ^ 2 + 2 * (Cm' * (1 + Real.log q) / q) ^ 2) * q ^ 3 := by gcongr
      _ = 2 * C₅ ^ 2 * a ^ 2 * q ^ 3 + 2 * ((Cm' * (1 + Real.log q) / q) ^ 2 * q ^ 3) := by ring
      _ ≤ _ := by linarith
  have a3 : (q / 2) ^ 2 ≤ q ^ 2 := by gcongr; linarith
  have a4 : (q / 2) ^ 3 ≤ q ^ 3 := by gcongr; linarith
  have a5 : 2 * Ha ^ 2 * (q / 2) ^ 3 + (q / 2) ^ 2 + (24 * a ^ 2 * (q / 2) ^ 3 + 4000 * Cm ^ 2 * (q / 2) ^ 2) +
      g ≤ (4 * C₅ ^ 2 + 24) * (a ^ 2 * q ^ 3 + G + (36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2) * q ^ 2) := by
    have b1 : 24 * a ^ 2 * (q / 2) ^ 3 ≤ 24 * a ^ 2 * q ^ 3 := by gcongr
    have b2 : 4000 * Cm ^ 2 * (q / 2) ^ 2 ≤ 4000 * Cm ^ 2 * q ^ 2 := by gcongr
    have b3 : 0 ≤ G := hG
    have b4 : 0 ≤ (36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2) * q ^ 2 := by positivity
    have b5 : 0 ≤ C₅ ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg b5 b3, mul_nonneg b5 b4]
  have a6 : (q / 2) ^ 2 * (1 + Real.log (q / 2)) ≤ q ^ 2 * (1 + Real.log q) ^ 2 := by
    have h1 : Real.log (q / 2) ≤ Real.log q := Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log (q / 2) := Real.log_nonneg (by linarith)
    calc _ ≤ q ^ 2 * (1 + Real.log q) := by gcongr
      _ ≤ _ := by gcongr; nlinarith
  set X := a ^ 2 * q ^ 3 + G + (36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2) * q ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hL0 : 0 ≤ L := by linarith
  have f1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a5 hK00) hL0
  have f2 := mul_le_mul_of_nonneg_left a6 hO10
  have f3 : 0 ≤ L * X := mul_nonneg hL0 hX0
  have e1 : (8 * K0 * (4 * C₅ ^ 2 + 24) + 1) * L * X = 8 * (L * (K0 * ((4 * C₅ ^ 2 + 24) * X))) + L * X := by ring
  rw [e1]
  have e2 : (8 * O1 + Eg) * (q ^ 2 * (1 + Real.log q) ^ 2) = 8 * (O1 * (q ^ 2 * (1 + Real.log q) ^ 2)) +
    Eg * (q ^ 2 * (1 + Real.log q) ^ 2) := by ring
  rw [e2]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Operation A from D.8 (with its terminals) and the split into eight children.** -/
theorem OpA_of_citations (h8 : D_8A P₀ c Pal) (hs : Core_split8 P₀ c Pal) : OpA_19 P₀ c Pal := by
  obtain ⟨cHA, hcHA, C₁, Cρ, h8⟩ := h8
  obtain ⟨C₅, hC₅, hs⟩ := hs
  by_cases hpos : 0 < P₀.h₀ ∧ 0 < c.hstar
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun k _ Cm _ => ⟨0, 0, 0, le_rfl, le_rfl, fun S hS => absurd ⟨?_, hS.d1.hspos⟩ hpos⟩⟩
    rw [← hS.same.h₀]; exact hS.d1.h0pos
  obtain ⟨hh0, hst⟩ := hpos
  set K0 := |C₁| + |Cρ| with hK0
  set cH1 := min cHA (c.hstar / (2 * max c.Cra 1)) with hcH1
  have hmx : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcH1p : 0 < cH1 := lt_min hcHA (by positivity)
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨8 * K0 * (4 * C₅ ^ 2 + 24) + 1, by positivity, min (min 1 (P₀.h₀ / 4)) (cH1 / (2 * (C₅ + 1))),
    lt_min (lt_min one_pos (by positivity)) (by positivity), fun k hk Cm hCm => ?_⟩
  obtain ⟨Cm', Eg, w₁, hCm', hEg, hs⟩ := hs k hk Cm hCm
  set rs := max (max (2 * (P₀.B : ℝ)) 2) (max (2 * Cm) (2 * (36 * Cm / P₀.h₀) ^ 2)) with hrs
  set Cm2 := max Cm' ((1 + P₀.h₀) * (2 * (P₀.B : ℝ)) ^ 2 + Cm * (1 + 2 * P₀.B * Real.log (2 + 2 * P₀.B))) with hCm2
  have hrs1 : 2 * (P₀.B : ℝ) ≤ rs := (le_max_left _ _).trans (le_max_left _ _)
  have hrs2 : 2 ≤ rs := (le_max_right _ _).trans (le_max_left _ _)
  have hrs3 : 2 * Cm ≤ rs := (le_max_left _ _).trans (le_max_right _ _)
  have hrs4 : 2 * (36 * Cm / P₀.h₀) ^ 2 ≤ rs := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨CB, CT, h8⟩ := h8 k hk rs Cm2 hrs1
  set O1 := |C₁| * (2 * |c.Mp| * rs ^ 3 + |CT|) + |CB| + |C₁| with hO1
  have hrs0 : 0 ≤ rs := by linarith
  have hO10 : 0 ≤ O1 := by positivity
  refine ⟨36 * Cm' ^ 2 + 1 + 4000 * Cm ^ 2, 8 * O1 + Eg, max w₁ (max (2 * rs) ((6 * Cm' / cH1) ^ 2)), by positivity,
    by positivity, ?_⟩
  intro S hS Q lam a L ext hQ hB hw₀ hfit hI ha0 ha hL hrat
  have hd := hS.d1
  have hPB : S.P.B = P₀.B := hS.same.B
  have hPh : S.P.h₀ = P₀.h₀ := hS.same.h₀
  have hq1 := (le_max_left _ _).trans hw₀
  have hq2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hw₀
  have hq3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hw₀
  have ha1 : a ≤ 1 := ha.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : a ≤ S.P.h₀ / 4 := by rw [hPh]; exact ha.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha3 : C₅ * a ≤ cH1 / 2 := by
    have h1 := ha.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨m, Sl, W, rW, I, u, emb, hSl, hvol, hW, hglue⟩ := hs S hS Q lam a ext hQ hB hq1 hfit hI ha0 ha1
  set q := Q.s with hq
  have hqq : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨l0, l1, l2⟩ := one_log_sq hqq
  set Ha := C₅ * a + Cm' * (1 + Real.log q) / q with hHa
  have hHa0 : 0 ≤ Ha := by positivity
  have hHa1 : Ha ≤ cH1 := by
    have h1 : 6 * Cm' / cH1 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le hq3
    rw [div_le_iff₀ hcH1p] at h1
    have h2 : Cm' * (1 + Real.log q) / q ≤ cH1 / 2 := by
      rw [div_le_iff₀ hq0]
      have h3 := Real.sq_sqrt hq0.le
      have h4 := Real.sqrt_nonneg q
      calc _ ≤ Cm' * (3 * Real.sqrt q) := by gcongr
        _ = (6 * Cm') * Real.sqrt q / 2 := by ring
        _ ≤ (Real.sqrt q * cH1) * Real.sqrt q / 2 := by gcongr
        _ = cH1 / 2 * (Real.sqrt q ^ 2) := by ring
        _ = _ := by rw [h3]
    linarith
  have hB0 : 0 < S.P.B := by obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hB1 : (1 : ℝ) ≤ S.P.B := by exact_mod_cast hB0
  -- the eight children
  have hchild := hglue (fun i => S.P.p * (W i).vol - L * (K0 * (2 * Ha ^ 2 * (q / 2) ^ 3 + (q / 2) ^ 2 +
      (24 * a ^ 2 * (q / 2) ^ 3 + 4000 * Cm ^ 2 * (q / 2) ^ 2) + (q / 2) ^ (2 + 20 * S.P.σ))) -
      O1 * ((q / 2) ^ 2 * (1 + Real.log (q / 2)))) fun t ht i e he => by
    obtain ⟨hn, hWs, hIne, hopp, hu, hWt⟩ := hW i
    obtain ⟨hwf, hnet, hpar, hstd, hemb, hpl, hsite⟩ := hWt t ht
    have hWB : (S.P.B : ℝ) ≤ (W i).s := by rw [hWs, hPB]; linarith
    have hW1 : 1 ≤ (W i).s := hB1.trans hWB
    have hgood : ∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → rs / 2 ≤ T.width (W i) → ¬ Bad S.P S.P.h₀ (W i) (rW i t) T := by
      intro T hT hTI hr hbad
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT hTI
      refine good_A hI hd.h0pos hd.six ha2 e0 ?_ ?_ (bad_of_raw e1 e3 e4 e5 e6 hbad)
      · rw [e3]; linarith
      · rw [e3]; exact stop_width hd.h0pos hCm (by linarith) (by rw [hPh]; linarith)
    have hfl : ∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → |flux S.P (W i) (rW i t) T| ≤
        a * T.width (W i) ^ 2 + Cm * (1 + T.width (W i) * Real.log (2 + T.width (W i))) := by
      intro T hT hTI
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT hTI
      rw [← (flux_of_raw e1 e4 e5 e6).1, ← e3]; exact hI.fl _ e0
    have hexp : (W i).s ^ (-Cm2) ≤ (W i).s ^ (-Cm') :=
      Real.rpow_le_rpow_of_exponent_le hW1 (neg_le_neg (le_max_left _ _))
    have h8' := h8 S hS (W i) (rW i t) (I i) (u i) Ha e hn (by rw [hWs]; linarith) he hIne
      ⟨hwf, hstd, hnet, hpar, hopp, fun T hT hTI => hgood T (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩) hTI
        (by unfold Tile.width; rw [(mem_tilesAt_D.1 hT).1, pow_zero, div_one, hWs]; linarith)⟩
      hu (hHa1.trans (min_le_left _ _)) hgood ?_ (fun b hb j hj => hexp.trans (hpl b hb j hj))
      (hsite.imp fun h1 h2 => hexp.trans (h1 h2))
    · have := child_A hst hrs1 (by linarith) hS h8' hWB hHa0 (hHa1.trans (min_le_right _ _)) (by linarith : 0 ≤ L)
        hgood hfl (fun Q' lam' v' J e' h1 h2 h3 h4 h5 h6 h7 => hrat Q' lam' v' J e' h1 h2 (by linarith) h4 h5 h6 h7)
      rwa [hWs] at this
    · -- bounded elementary counts
      intro T hT hTI
      have hT' : T ∈ allTiles S.P.B (W i) := Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
      obtain ⟨e0, e1, -, e3, e4, e5, e6⟩ := hemb T hT' hTI
      have eK : KP (W i) (rW i t) T = KP Q lam (emb i T) := by unfold KP; rw [e4]
      have hwB : (S.P.B : ℝ) ≤ T.width (W i) := width_ge hB0 hWB hT'
      have hw2 : T.width (W i) ≤ 2 * P₀.B := by
        have h1 := lt_two_pow_lastLevel (B := S.P.B) (Q := W i)
        unfold Tile.width
        rw [(mem_tilesAt_D.1 hT).1, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by linarith)] at h1
        rw [← hPB]; linarith
      rw [eK]
      have hP0 : (0 : ℝ) ≤ P₀.B := by positivity
      by_cases hf : T.f.temporal = true
      · have : KP Q lam (emb i T) = 0 := by
          unfold KP onTile
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro b hb hb'
          have := ((hI.wf b hb).2.2.2.1 (hI.half b hb)).1
          simp only [decide_eq_true_eq] at hb'
          rw [hb'.1, e1, hf] at this; simp at this
        rw [this]; push_cast; exact hCm'.trans (le_max_left _ _)
      · refine (hI.cnt _ e0 (by rw [e1]; simpa using hf)).trans (le_trans ?_ (le_max_right _ _))
        rw [e3]
        have h3 : 0 ≤ T.width (W i) := by linarith
        have h4 : 0 ≤ Real.log (2 + T.width (W i)) := Real.log_nonneg (by linarith)
        have h5 : a + 6 * ((S.P.B : ℝ) ^ 2)⁻¹ ≤ 1 + P₀.h₀ := by have s6 := hd.six; have p6 := hd.h0pos; rw [hPh] at s6 p6; linarith
        gcongr
  refine le_trans ?_ hchild
  rw [EReal.coe_le_coe_iff]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hvol, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  unfold errA
  have hσ := hS.exp.σpos
  exact arith_A (by linarith) hL hK00 hO10 hHa (by positivity)
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))

#print axioms child_A
#print axioms OpA_of_citations
end FH
