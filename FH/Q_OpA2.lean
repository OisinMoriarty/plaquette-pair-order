/-
FH.Q_OpA2: (1) **Operation A (D12) from Lemma D.8 alone**: `FH.X.D_8A → OpA_19Q`; the proof is that of `FH.X.OpA_of_citationsR` (copied) with `Core_split8R` replaced by the proved `core_split8Q`. `OpA_19Q` is `FH.OpA_19` for
states whose potential vanishes on the empty set and on non-connected sets. (2) the hypotheses of `Core_split8Q` hold for a cell with nonzero anchor at the bound `a ≤ h₀/4`, `h₀ = 1/400`, `𝖡 = 8192`. No axioms, no `sorry`.
-/
import FH.Q_OpA
import FH.S4_Hyp8
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.QG
open FH FH.X
/-- `FH.OpA_19` with `Supp` -/
def OpA_19Q (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C' > 0, ∃ cA > 0, ∀ k : ℝ, KOk P₀ c k → ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O w₀ : ℝ, 0 ≤ C'' ∧ 0 ≤ O ∧
  ∀ (S : State), MOk P₀ (c.kk k) S → Supp S.Φ →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near (c.kk k) Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam →
    InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ cA → 1 ≤ L → DR.RatioBelowv (c.kk k) Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)
set_option maxHeartbeats 1000000 in
/-- **Operation A from D.8** -/
theorem OpA_Q {P₀ : Params} {c : DConst} {Pal : Palette} (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N) (h8 : FH.X.D_8A P₀ c Pal) : OpA_19Q P₀ c Pal := by
  have hs := core_split8Q P₀ c Pal hfit hnum
  obtain ⟨cHA, hcHA, C₁, Cρ, h8⟩ := h8
  obtain ⟨C₅, hC₅, hs⟩ := hs
  by_cases hpos : 0 < P₀.h₀ ∧ 0 < c.hstar
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun k _ Cm _ => ⟨0, 0, 0, le_rfl, le_rfl, fun S hS _ => absurd ⟨?_, hS.d1.hspos⟩ hpos⟩⟩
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
  intro S hS hE Q lam a L ext hQ hB hw₀ hfit hI ha0 ha hL hrat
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
  obtain ⟨m, Sl, W, rW, I, u, emb, hSl, hvol, hW, hglue⟩ := hs S hS hE Q lam a ext hQ hB hq1 hfit hI ha0 (hPh ▸ ha2)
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
    obtain ⟨hwf, hnet, hpar, hstd, hemb, hpl, hsite, hhalf, hgap⟩ := hWt t ht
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
      (hsite.imp fun h1 h2 => hexp.trans (h1 h2)) hhalf hgap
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

#print axioms OpA_Q
/-! ## The hypotheses hold in one nondegenerate case with extreme constants -/
open FH.S4 FH.R4 FH.DR in
/-- For every `w₀`: a state (`Φ = 0`), a palette with capacity, and an interior cell of the cube of `S4_Cube`, temporal anchor `41943/8192²` just below the bound `h₀/4 = 1/1600`, `h₀ = 1/400`, `𝖡 = 8192`, `C_m = 4`. -/
theorem split8_hyp (w₀ : ℝ) : ∃ (Pal : Palette) (S : State) (Q : Box) (lam : Record) (a : ℝ), let P₀ := exP 1 0 one_pos
    Pal.Fits P₀.B ∧ 2 * (P₀.B ^ 2 + 16) ≤ Pal.N ∧ KOk P₀ (exC 0) 33792 ∧ MOk P₀ ((exC 0).kk 33792) S ∧ Supp S.Φ ∧ Near ((exC 0).kk 33792) Q ∧ (S.P.B : ℝ) ≤ Q.s ∧ w₀ ≤ Q.s ∧ Ext.ok Q lam .open_ ∧
      InhPorts S.P 4 a Q lam ∧ 0 < a ∧ a ≤ P₀.h₀ / 4 ∧ P₀.h₀ / 4 < a + 1 / 10 ^ 8 := by
  have t : Tendsto (fun n : ℕ => (hh 5 n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_id)
    have a := gB_pos 5
    have b : n < 2 ^ n := Nat.lt_two_pow_self
    show n ≤ gB 5 * 2 ^ n; nlinarith
  have t2 : Tendsto (fun x : ℝ => x ^ (-(4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  obtain ⟨n, hn, n1, hw, hg⟩ := ((hq_ex 2).and ((eventually_ge_atTop 1).and ((t.eventually_ge_atTop w₀).and ((t2.comp t).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num)))))).exists
  have hz0 := hz_ext n n1 hn 0
  have hz : Hz 5 n 2 0 41943 33386660 exS1.P (1 / 400) := ⟨hz0.hy, by norm_num [gB], n1, by norm_num [gB], by norm_num [gB], by norm_num [gB, exS1, exP], by norm_num [gB, exS1, exP], by norm_num [gB]⟩
  obtain ⟨ts, hts⟩ := SL_ne (e := 2)
  have e0 : 0 ≤ (exC 0).cP := by norm_num [exC]
  have hB : (exS1.P.B : ℝ) = gB 5 := by rw [hz.hy.B]
  refine ⟨mkPal (2 * (8192 ^ 2 + 16)) _ (by positivity), exS1, cel 5 n ⟨1, 1, 1⟩, rc2 5 n 2 0 41943 33386660 ts ⟨1, 1, 1⟩, Aq 5 41943, mkPal_fits _ _ (by norm_num [exP]), by norm_num [exP, mkPal], by norm_num [KOk, exP, exC], exS1_ok,
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩, near_cel _ (show (0 : ℝ) ≤ 33792 by norm_num) e0, ?_, hw, trivial,
    FH.S4.inh hz (by norm_num [exS1, exP]) hts ⟨by norm_num, by norm_num, by norm_num⟩ (by decide) hg, by norm_num [Aq, gB], by norm_num [Aq, gB, exP], by norm_num [Aq, gB, exP]⟩
  rw [hB]; show ((gB 5 : ℕ) : ℝ) ≤ ((gB 5 * 2 ^ n : ℕ) : ℝ)
  exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
#print axioms split8_hyp
end FH.QG
