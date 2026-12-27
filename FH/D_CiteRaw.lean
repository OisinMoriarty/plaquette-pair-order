/-
FH.D_CiteRaw: the step used in Operation A, D.17″, D.17 and D.20: a cell with raw faces is filled by Lemma D.8 / D.8′ and
Theorem D.14. `raw_cell` applies (P5) to every regular box of the decomposition, (A5) to the terminals, and adds up.
All hypotheses of (P5) for these boxes are discharged (near-cube, `𝖡 ≤ s ≤ D`, `J ≤ h_*` from (a) and (D1)).
The bulk term `p·|terminals|`, which the text does not mention, is bounded here by the bad volume.
-/
import FH.D_Stmt2
import FH.D_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}

open Classical in
/-- `∑ F_P²/r_P` over all good raw tiles (the visited ones are among them) -/
def rawSum (P : Params) (h : ℝ) (W : Box) (lamW : Record) (I : Finset Face) : ℝ :=
  ∑ T ∈ (allTiles P.B W).filter (fun T => T.f ∈ I ∧ ¬ Bad P h W lamW T), flux P W lamW T ^ 2 / T.width W
open Classical in
/-- `∑_{bad} r_P³` over the bad raw tiles -/
def badVol (P : Params) (h : ℝ) (W : Box) (lamW : Record) (I : Finset Face) : ℝ :=
  ∑ T ∈ (allTiles P.B W).filter (fun T => T.f ∈ I ∧ Bad P h W lamW T), T.width W ^ 3

theorem near_vol {P : Params} (hd : D1 P c) {Q : Box} (hQ : Near c Q) (hB : (P.B : ℝ) ≤ Q.s) :
    0 ≤ Q.vol ∧ Q.vol ≤ 2 * Q.s ^ 3 := by
  obtain ⟨-, h1, h2, h3⟩ := hQ
  have hK : Kn c Q.s ≤ Q.s / 8 := by
    unfold Kn
    refine (min_le_right _ _).trans ?_
    linarith [hd.BcP]
  have a1 := (abs_le.1 h1).2
  have a2 := (abs_le.1 h2).2
  have a3 := (abs_le.1 h3).2
  have b1 : (0 : ℝ) ≤ Q.L1 := by positivity
  have b2 : (0 : ℝ) ≤ Q.L2 := by positivity
  have b3 := Q.hlen.le
  have hs : 0 ≤ Q.s := le_trans (by positivity) hB
  unfold Box.vol
  refine ⟨by positivity, ?_⟩
  calc (Q.L1 : ℝ) * Q.L2 * Q.len ≤ (9 / 8 * Q.s) * (9 / 8 * Q.s) * (9 / 8 * Q.s) := by gcongr <;> linarith
    _ ≤ 2 * Q.s ^ 3 := by have : 0 ≤ Q.s ^ 3 := by positivity
                          nlinarith

/-- `J_U ≤ h_*` for the regular boxes of D.8 ("(P5) applies to them", after (D1)), for `h ≤ 2h₀`. -/
theorem anchors_ok {P : Params} (hd : D1 P c) {h Ha : ℝ} (hh : h ≤ 2 * P.h₀) (hHa : c.Cra * Ha ≤ c.hstar / 2) :
    c.Cra * (Ha + h + ((P.B : ℝ) ^ 2)⁻¹) ≤ c.hstar := by
  have h1 := hd.hh
  have h2 := hd.hB
  have h3 := hd.Cra1
  have h4 := hd.hspos
  have : c.Cra * h ≤ c.Cra * (2 * P.h₀) := by gcongr
  nlinarith

set_option maxHeartbeats 3000000 in
theorem raw_cell (h14 : D_14 A P₀ c Pal) (h8 : D_8' P₀ c Pal) :
    ∃ cH > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ K' L₀ : ℝ, 0 ≤ K' ∧ ∀ (S : State) (D : ℝ),
    StateOk P₀ c S → SPrior_D A c S D →
    ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
      (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Q.s ≤ D → Near c Q → Near c W →
      (S.P.B : ℝ) ≤ W.s → ext.fits W lamW → I.Nonempty →
      (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
      CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
      SepStd S.P Csep Q lam W lamW I →
      (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ cH →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - K * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I +
          W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) +
          (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW) := by
  classical
  obtain ⟨L, hL, h14⟩ := h14
  obtain ⟨cH, hcH, C₁, Cρ, h8⟩ := h8
  by_cases hst : 0 < c.hstar
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun rs _ _ => ⟨0, 0, le_rfl, fun S D hS => absurd hS.d1.hspos hst⟩⟩
  have hCm : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min cH (c.hstar / (2 * max c.Cra 1)), lt_min hcH (by positivity), L * (|C₁| + |Cρ|), by positivity,
    fun rs Csep hrs => ?_⟩
  obtain ⟨CB, C, L₀, h8⟩ := h8 rs Csep hrs
  have hrs0 : 0 ≤ rs := le_trans (by positivity) hrs
  refine ⟨16 * |c.Mp| + 2 * |c.Mp| * |C₁| * rs + |C| * (1 + rs ^ 3) + |CB| + |C₁|, L₀, by positivity, ?_⟩
  intro S D hS hprior h mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Ttest ext hh hh2 hm1 hm2 hL0 hWQ hQD hQn hWn hBW hfit hI
    hζ hTt hEL hroot hraw hcondQ hsep hstd hbadw hRB hvHa hHa0 hHa hT0 hN0
  have hd := hS.d1
  obtain ⟨R, hR, hG, y, hy, hysum⟩ := h8 S hS h mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Ttest ext hh hh2 hm1 hm2 hL0 hWQ hQn hWn
    hBW hfit hI hζ hTt hEL hroot hraw hcondQ hsep hstd hbadw hRB hvHa (hHa.trans (min_le_left _ _)) hT0 hN0
  have hB1 : (1 : ℝ) ≤ S.P.B := by
    obtain ⟨i, hi⟩ := hd.Bdy
    have : 1 ≤ S.P.B := by rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
    exact_mod_cast this
  have hW1 : 1 ≤ W.s := hB1.trans hBW
  have hQ1 : 1 ≤ Q.s := hW1.trans hWQ
  have hσ := hS.exp.σpos
  have hanch : c.Cra * (Ha + h + ((S.P.B : ℝ) ^ 2)⁻¹) ≤ c.hstar := by
    refine anchors_ok hd hh2 ?_
    have h1 := hHa.trans (min_le_right _ _)
    rw [max_eq_left hd.Cra1, le_div_iff₀ (by linarith [hd.Cra1])] at h1
    linarith
  obtain ⟨vis, hvis, hvis2, J, hJ, hJsum⟩ := hR.b
  set J' : Fin R.nU → ℝ := fun i => min (J i) c.hstar with hJ'
  have hvJ : ∀ i f, |R.vU i f| ≤ J' i := fun i f => le_min (hJ i f) ((hR.a i f).trans hanch)
  have hJ0 : ∀ i, 0 ≤ J' i := fun i => (abs_nonneg _).trans (hvJ i .tlo)
  -- (P5) for the regular boxes, (A5) for the terminals
  have hglue := hG (fun i => S.P.p * (R.U i).vol - L * Wc S.P (R.U i).s (J' i)) y fun t ht =>
    ⟨fun i e he => h14 S D hS hprior (R.U i) (R.recU i t) (R.vU i) (J' i) e (hR.reg i).1 (hR.reg i).2.1
        ((hR.reg i).2.2.1.trans (hWQ.trans hQD)) he ((hR.reg i).2.2.2 t ht) (hvJ i) (min_le_right _ _),
      fun i e he => hy t ht i e he⟩
  refine le_trans ?_ hglue
  rw [EReal.coe_le_coe_iff]
  -- accounting
  have hUs : ∀ i, 0 ≤ (R.U i).s := fun i => by linarith [(hR.reg i).2.1]
  have hTs : ∀ i, 0 ≤ (R.T i).s := fun i => by linarith [(hR.termNear i).2.1]
  have hrawpos : ∀ T ∈ allTiles S.P.B W, 0 ≤ flux S.P W lamW T ^ 2 / T.width W := fun T hT => by
    have := width_ge (by exact_mod_cast hB1) hBW hT
    have : 0 ≤ T.width W := by linarith
    positivity
  have hvs : ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W ≤ rawSum S.P h W lamW I := by
    unfold rawSum
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => Finset.mem_filter.2 ⟨hvis hT, hvis2 T hT⟩) fun T hT _ =>
      hrawpos T (Finset.mem_filter.1 hT).1
  have hrs' : 0 ≤ rawSum S.P h W lamW I := Finset.sum_nonneg fun T hT => hrawpos T (Finset.mem_filter.1 hT).1
  have hvs0 : 0 ≤ ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W := Finset.sum_nonneg fun T hT => hrawpos T (hvis hT)
  have hW0 : 0 ≤ W.s := by linarith
  set E := T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I with hE
  have hE0 : 0 ≤ T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 := by positivity
  have h1 : ∑ i, J' i ^ 2 * (R.U i).s ^ 3 ≤ |C₁| * E := by
    calc ∑ i, J' i ^ 2 * (R.U i).s ^ 3 ≤ ∑ i, J i ^ 2 * (R.U i).s ^ 3 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hJ0 i
          have := hUs i
          have : J' i ≤ J i := min_le_left _ _
          gcongr
      _ ≤ _ := hJsum
      _ ≤ |C₁| * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + ∑ T ∈ vis, flux S.P W lamW T ^ 2 / T.width W) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := by rw [hE]; gcongr
  have h2 : ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) ≤ |Cρ| * W.s ^ (2 + 20 * S.P.σ) :=
    hR.b2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  -- volume of the terminals
  obtain ⟨bad, hb1, hb2⟩ := hR.c1
  have hbv : 0 ≤ badVol S.P h W lamW I := Finset.sum_nonneg fun T hT => by
    have := width_ge (by exact_mod_cast hB1) hBW (Finset.mem_filter.1 hT).1
    have : 0 ≤ T.width W := by linarith
    positivity
  have hvolT : ∑ i, (R.T i).vol ≤ 16 * badVol S.P h W lamW I + 2 * |C₁| * rs * W.s ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => rs < (R.T i).s)]
    refine add_le_add ?_ ?_
    · have e : ∀ i ∈ Finset.univ.filter (fun i => rs < (R.T i).s), (R.T i).vol ≤ 16 * (bad i).width W ^ 3 := by
        intro i hi
        have h3 := (hb1 i (Finset.mem_filter.1 hi).2).2.2.2
        refine (near_vol hd (hR.termNear i).1 (hR.termNear i).2.1).2.trans (le_of_eq ?_)
        rw [h3]; ring
      refine (Finset.sum_le_sum e).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.sum_image (f := fun T : Tile => T.width W ^ 3) (g := bad) (fun i hi j hj hij =>
        hb2 i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij)]
      unfold badVol
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hT
        obtain ⟨g1, g2, g3, -⟩ := hb1 i (Finset.mem_filter.1 hi).2
        exact Finset.mem_filter.2 ⟨g1, g2, g3⟩
      · have := width_ge (by exact_mod_cast hB1) hBW (Finset.mem_filter.1 hT).1
        have : 0 ≤ T.width W := by linarith
        positivity
    · by_cases hrz : rs = 0
      · exfalso
        have : (0 : ℝ) < P₀.B := by rw [← hS.same.B]; linarith
        linarith
      have hrp : 0 < rs := lt_of_le_of_ne hrs0 (Ne.symm hrz)
      have hcard := hR.c2
      have e2 : Finset.univ.filter (fun i => ¬ rs < (R.T i).s) = Finset.univ.filter (fun i => (R.T i).s ≤ rs) :=
        Finset.filter_congr fun i _ => not_lt
      rw [e2]
      refine (Finset.sum_le_card_nsmul _ _ (2 * rs ^ 3) fun i hi => ?_).trans ?_
      · refine (near_vol hd (hR.termNear i).1 (hR.termNear i).2.1).2.trans ?_
        have := (Finset.mem_filter.1 hi).2
        have := hTs i
        gcongr
      · rw [nsmul_eq_mul]
        have h4 : C₁ * (W.s / rs) ^ 2 ≤ |C₁| * (W.s / rs) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        calc _ ≤ |C₁| * (W.s / rs) ^ 2 * (2 * rs ^ 3) := mul_le_mul_of_nonneg_right (hcard.trans h4) (by positivity)
          _ = 2 * |C₁| * rs * W.s ^ 2 := by field_simp
  have hvT0 : 0 ≤ ∑ i, (R.T i).vol := Finset.sum_nonneg fun i _ => (near_vol hd (hR.termNear i).1 (hR.termNear i).2.1).1
  have h3 : S.P.p * ∑ i, (R.T i).vol ≤ |c.Mp| * (16 * badVol S.P h W lamW I + 2 * |C₁| * rs * W.s ^ 2) := by
    have := (le_abs_self _).trans (hS.pr.trans (le_abs_self _))
    calc _ ≤ |c.Mp| * ∑ i, (R.T i).vol := by gcongr
      _ ≤ _ := by gcongr
  -- the terms of (A5)
  have hlogQ : 0 ≤ Real.log Q.s := Real.log_nonneg hQ1
  have hlogW : 0 ≤ Real.log W.s := Real.log_nonneg hW1
  set Z1 := Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) with hZ1
  set Z2 := (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s with hZ2
  have hZ2' : 0 ≤ Z2 := by
    have : 0 ≤ max rs (2 * Q.s ^ ζ₀) := hrs0.trans (le_max_left _ _)
    have : 0 < Q.s := by linarith
    positivity
  have hZ1' : Q.s ^ 2 + badVol S.P h W lamW I ≤ Z1 := by
    have a1 : 1 ≤ Q.s ^ (4 * S.P.σ) := Real.one_le_rpow hQ1 (by positivity)
    have a2 : 0 ≤ Q.s ^ (2 * S.P.σ) := by positivity
    have a3 : 0 ≤ Q.s ^ 2 + badVol S.P h W lamW I := by positivity
    have a4 : Q.s ^ 2 + badVol S.P h W lamW I ≤ (1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL := by nlinarith
    rw [hZ1]
    calc _ ≤ 1 * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) := by linarith
      _ ≤ _ := by gcongr
  have h4 : -∑ i, y i ≤ |C| * (Z1 + Z2 + rs ^ 3 * (Q.s ^ 2 * Real.log Q.s)) := by
    refine hysum.trans ?_
    have e : C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
        ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
        C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s =
        C * (Z1 + Z2 + rs ^ 3 * (Q.s ^ 2 * Real.log Q.s)) := by
      rw [hZ1, hZ2]; unfold badVol; ring
    refine (le_of_eq ?_).trans ((le_of_eq e).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ?_))
    · congr!
    · have : 0 ≤ Q.s ^ 2 := by positivity
      have : 0 ≤ Z1 := by linarith
      positivity
  have h5 : (CB + C₁ * S.P.ε₀) * W.s ^ 2 * Real.log W.s ≤ (|CB| + |C₁|) * (Q.s ^ 2 * Real.log Q.s) := by
    have a1 : CB + C₁ * S.P.ε₀ ≤ |CB| + |C₁| := by
      have b1 := hS.eps
      have b2 := hS.pot.small
      have : C₁ * S.P.ε₀ ≤ |C₁| * 1 := by
        calc C₁ * S.P.ε₀ ≤ |C₁| * S.P.ε₀ := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
      linarith [le_abs_self CB]
    have a2 : W.s ^ 2 * Real.log W.s ≤ Q.s ^ 2 * Real.log Q.s := by
      have : Real.log W.s ≤ Real.log Q.s := Real.log_le_log (by linarith) hWQ
      gcongr
    rw [mul_assoc]
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have hx : ∑ i, (S.P.p * (R.U i).vol - L * Wc S.P (R.U i).s (J' i)) =
      S.P.p * W.vol - S.P.p * ∑ i, (R.T i).vol - L * ∑ i, J' i ^ 2 * (R.U i).s ^ 3 - L * ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) := by
    have e := hR.volume
    have e' : ∑ i, (R.U i).vol = W.vol - ∑ i, (R.T i).vol := by linarith
    unfold Wc
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, e']; ring
  rw [hx]
  have k1 : L * ∑ i, J' i ^ 2 * (R.U i).s ^ 3 ≤ L * (|C₁| * E) := by gcongr
  have k2 : L * ∑ i, (R.U i).s ^ (2 + 20 * S.P.σ) ≤ L * (|Cρ| * W.s ^ (2 + 20 * S.P.σ)) := by gcongr
  have hG0 : 0 ≤ W.s ^ (2 + 20 * S.P.σ) := by positivity
  have hEE : 0 ≤ E := by rw [hE]; linarith
  have k3 : L * (|C₁| * E) + L * (|Cρ| * W.s ^ (2 + 20 * S.P.σ)) ≤ L * (|C₁| + |Cρ|) * (E + W.s ^ (2 + 20 * S.P.σ)) := by
    have := mul_nonneg (mul_nonneg hL.le (abs_nonneg C₁)) hG0
    have := mul_nonneg (mul_nonneg hL.le (abs_nonneg Cρ)) hEE
    nlinarith
  have hQl : 0 ≤ Q.s ^ 2 * Real.log Q.s := by positivity
  have hWQ2 : W.s ^ 2 ≤ Q.s ^ 2 := by gcongr
  have hM := abs_nonneg c.Mp
  have hZ0 : 0 ≤ Z1 := le_trans (by positivity) hZ1'
  set Y := Z1 + Z2 + Q.s ^ 2 * (1 + Real.log Q.s) with hY
  have hq2 : 0 ≤ Q.s ^ 2 := by positivity
  have hYe : Y = Z1 + Z2 + (Q.s ^ 2 + Q.s ^ 2 * Real.log Q.s) := by rw [hY]; ring
  have y0 : 0 ≤ Y := by linarith
  have y1 : badVol S.P h W lamW I ≤ Y := by linarith
  have y2 : W.s ^ 2 ≤ Y := by linarith
  have y3 : Q.s ^ 2 * Real.log Q.s ≤ Y := by linarith
  have y4 : Z1 + Z2 ≤ Y := by linarith
  clear_value Y Z1 Z2 E J'
  have m1 : |c.Mp| * (16 * badVol S.P h W lamW I + 2 * |C₁| * rs * W.s ^ 2) ≤ (16 * |c.Mp| + 2 * |c.Mp| * |C₁| * rs) * Y := by
    calc _ ≤ |c.Mp| * (16 * Y + 2 * |C₁| * rs * Y) := by gcongr
      _ = _ := by ring
  have m2 : |C| * (Z1 + Z2 + rs ^ 3 * (Q.s ^ 2 * Real.log Q.s)) ≤ |C| * (1 + rs ^ 3) * Y := by
    calc _ ≤ |C| * (Y + rs ^ 3 * Y) := by gcongr
      _ = _ := by ring
  have m3 : (|CB| + |C₁|) * (Q.s ^ 2 * Real.log Q.s) ≤ (|CB| + |C₁|) * Y := by gcongr
  have fin : (16 * |c.Mp| + 2 * |c.Mp| * |C₁| * rs + |C| * (1 + rs ^ 3) + |CB| + |C₁|) * Y =
      (16 * |c.Mp| + 2 * |c.Mp| * |C₁| * rs) * Y + |C| * (1 + rs ^ 3) * Y + (|CB| + |C₁|) * Y := by ring
  linarith
#print axioms raw_cell
end FH
