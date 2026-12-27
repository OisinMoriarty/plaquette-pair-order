/-
FH.X_D17: Theorem D.17 from the corrected Lemma D.8′ and the corrected grid data. The proofs are those of FH.DR_Cite17, FH.DX_D17.
No axioms, no `sorry`.
-/
import FH.X_Raw
import FH.DX_D17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

open Classical in
/-- `DR.D_8'v` with `SlotsC` instead of `SepStd` -/
def D_8'v (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB C L₀ : ℝ, ∀ (S : State),
  StateOk P₀ c S → MeasOk S.Φ → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
    (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near c Q → Near c W →
    (S.P.B : ℝ) ≤ W.s → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SlotsC Pal S.P Csep rs ζ₀ Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ GlueDv S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

set_option maxHeartbeats 3000000 in
theorem raw_cell_v (h14 : D_14g A P₀ c Pal Ok) (h8 : D_8'v P₀ c Pal) :
    ∃ cH > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ K' L₀ : ℝ, 0 ≤ K' ∧ ∀ (S : State) (D : ℝ),
    StateOk P₀ c S → SPrior_D A c S D → Ok S D → MeasOk S.Φ →
    ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
      (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Q.s ≤ D → Near c Q → Near c W →
      (S.P.B : ℝ) ≤ W.s → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
      (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
      CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
      SlotsC Pal S.P Csep rs ζ₀ Q lam W lamW I →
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
  intro S D hS hprior hOk hMe h mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Ttest ext hh hh2 hm1 hm2 hL0 hWQ hQD hQn hWn hBW hrsW hfit hI
    hζ hTt hEL hroot hraw hcondQ hsep hstd hbadw hRB hvHa hHa0 hHa hT0 hN0
  have hd := hS.d1
  obtain ⟨R, hR, hG, y, hy, hysum⟩ := h8 S hS hMe h mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Ttest ext hh hh2 hm1 hm2 hL0 hWQ hQn hWn
    hBW hrsW hfit hI hζ hTt hEL hroot hraw hcondQ hsep hstd hbadw hRB hvHa (hHa.trans (min_le_left _ _)) hT0 hN0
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
    ⟨fun i e he => h14 S D hS hprior hOk (R.U i) (R.recU i t) (R.vU i) (J' i) e (hR.reg i).1 (hR.reg i).2.1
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


theorem D8'v_of (h : D_8'_c P₀ c Pal) {k : ℝ} (hk : KOk P₀ c k) : D_8'v P₀ (c.kk k) Pal := by
  obtain ⟨cH, hcH, C₁, Cρ, _, _, h⟩ := h
  refine ⟨cH, hcH, C₁, Cρ, fun rs Csep hrs => ?_⟩
  obtain ⟨CB, C, L₀, h⟩ := h k hk rs Csep hrs
  exact ⟨CB, C, L₀, fun S hS hM h' mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Tt ext a1 a2 a3 a4 a5 a6 _ a8 _ a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    a21 a22 a23 a24 a25 a26 => h S ⟨hS, hM⟩ h' mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Tt ext a1 a2 a3 a4 a5 a6 a8 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
      a20 a21 a22 a23 a24 a25 a26⟩

/-- the grid data: geometry, exact balance and parity, regular data; no kernel and no smallness of anchors in absolute
terms (only `≤ Hb·a`). Root raw tiles are NOT asserted to be good. -/
structure Grid17Ok (Pal : Palette) (P : Params) (c : DConst) (D a ε' Hb Cm Csep : ℝ) (j Nc : ℕ) {N : ℕ} (v : Fin N → V3_D)
    (Q : Box) (lam : Record) (G : Grid17 N) : Prop where
  ne : G.Sl.Nonempty
  card : G.nE + G.nU + G.nV + G.nW ≤ Nc
  vol : ∑ i, (G.E i).vol + ∑ i, (G.U i).vol + ∑ i, (G.V i).vol + ∑ i, (G.W i).vol = Q.vol
  exposed : ∀ i, (G.E i).IsNearCube (c.k₀ / 2 + 4 * c.cP) ∧ (G.E i).s = D / 2 ^ j ∧ PerCompat (G.E i) ∧
    (∀ f, |G.uE i f - a * f.dot (v (G.kE i))| ≤ ε' / 2 * a) ∧ ∀ t ∈ G.Sl, Regular Pal P (G.E i) (G.rE i t) (G.uE i)
  regular : ∀ i, CellOk c D j (G.U i) ∧ (∀ f, |G.uU i f| ≤ G.JU i) ∧ G.JU i ≤ Hb * a ∧
    ∀ t ∈ G.Sl, Regular Pal P (G.U i) (G.rU i t) (G.uU i)
  inherited : ∀ i, CellOk c D j (G.V i) ∧ 0 ≤ G.JV i ∧ G.JV i ≤ Hb * a ∧ ∀ t ∈ G.Sl, InhPorts P Cm (G.JV i) (G.V i) (G.rV i t)
  raw : ∀ i, CellOk c D j (G.W i) ∧ (∀ f ∉ G.I i, |G.uW i f| ≤ G.HW i) ∧ 0 ≤ G.HW i ∧ G.HW i ≤ Hb * a ∧ (G.I i).Nonempty ∧
    (¬ (.x1lo ∈ G.I i ∧ .x1hi ∈ G.I i) ∧ ¬ (.x2lo ∈ G.I i ∧ .x2hi ∈ G.I i) ∧ ¬ (.tlo ∈ G.I i ∧ .thi ∈ G.I i)) ∧
    ∀ t ∈ G.Sl, WellFormed (G.W i) (G.rW i t) ∧ netCount (G.W i) (G.rW i t) = 0 ∧ netParity (G.W i) (G.rW i t) = 0 ∧
      (∀ f ∉ G.I i, RegFace Pal P (G.W i) (G.rW i t) f (G.uW i f)) ∧ RawEmb P.B Q lam (G.W i) (G.rW i t) (G.I i) (G.emb i) ∧
      (∀ b ∈ (G.rW i t).added, b ∈ lam.added) ∧ SepC Pal P Csep Q lam (G.W i) (G.rW i t) (G.I i)
  inj : ∀ i i' T T', T ∈ allTiles P.B (G.W i) → T.f ∈ G.I i → T' ∈ allTiles P.B (G.W i') → T'.f ∈ G.I i' →
    G.emb i T = G.emb i' T' → i = i' ∧ T = T'

/-- `DR.Core_grid17v` with the corrected `Grid17Ok` -/
def Core_grid17v (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop) : Prop :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C₁ : ℝ, Cmin q l < ENNReal.ofReal C₁ → ∀ Λ : ℝ, 0 ≤ Λ → ∃ Mv > 0, ∃ ε₁ > 0, ∀ ε' > 0,
    ∃ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) ∧
    ∀ j₁ : ℕ, ∃ j ≥ j₁, ∃ (Nc : ℕ) (Hb Cm Eg Cs : ℝ), 0 ≤ Cm ∧ ∀ᶠ n in atTop, ∃ G : Grid17 N,
      let P := (R.S n).P; let D := R.D n; let a := aR P D
      Grid17Ok Pal P c D a ε' Hb Cm (max Csep Cs) j Nc v (Q n) (lam n) G ∧ Glue17v (R.S n) D Eg G (Q n) (lam n) (ext n) ∧
      ∑ i, a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁) +
        Λ * (∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 + ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 + ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3) ≤
        C₁ * TR P D

set_option maxHeartbeats 4000000 in
/-- **Theorem D.17 from its corrected citations**, for runs with the side condition `Ok`. -/
theorem D_17g_of1 (hOkM : ∀ S D, Ok S D → MeasOk S.Φ) (h14 : D_14g A P₀ c Pal Ok) (h17 : D_17''g A P₀ c Pal Ok) (h8 : D_8'v P₀ c Pal)
    (hA : OpA1 P₀ c Pal) (hcore : Core_grid17v A P₀ c Pal Ok) : D_17g A P₀ c Ok := by
  intro R hRO qj q hq Q lam ext A₅ Csep l hQ hcl0 hflux htot C hC
  have hcl := fun n => (hcl0 n).1
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hraw := raw_cell_v h14 h8
  obtain ⟨L, hL1, h14⟩ := D_14g_one h14
  have hL : 0 < L := by linarith
  obtain ⟨cH, hcH, K, hK, hraw⟩ := hraw
  obtain ⟨C', hC', cA, hcA, hA⟩ := hA
  obtain ⟨C₁, hC₁0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC
  have hCC : C₁ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₁0).1 h2
  set δ := C - C₁ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Λ := L + C' * L + 2 * K with hΛ
  obtain ⟨Mv, hMv, ε₁, hε₁, hcore⟩ := hcore R hRO qj q hq Q lam ext A₅ Csep l hQ hcl0 hflux htot C₁ h1 Λ (by positivity)
  obtain ⟨ε', hε', h17⟩ := D17_exposed_v h17 Mv hMv ε₁ hε₁
  obtain ⟨N, z, v, hzv, hcore⟩ := hcore ε' hε'
  obtain ⟨j₁, h17⟩ := h17 R hRO qj q hq N z v hzv
  -- the visited sums are small for `j` large
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℕ, ∀ j ≥ j₂, K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j))) ≤ δ / 4 := by
    have h3 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(P₀.σ * j))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (-P₀.σ)) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      refine h4.congr fun j => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h5 := (h3.const_mul A₅).const_mul K
    rw [mul_zero, mul_zero] at h5
    exact eventually_atTop.1 (h5.eventually_le_const (by linarith))
  obtain ⟨j, hj, Nc, Hb, Cm, Eg, Cs, hCm, hcore⟩ := hcore (max j₁ j₂)
  obtain ⟨C'', O, w₀, hA⟩ := hA Cm hCm
  have hBp : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  set rs : ℝ := 2 * P₀.B with hrs
  obtain ⟨K', L₀, hK', hraw⟩ := hraw rs (max Csep Cs) le_rfl
  have hd0 := (R.ok 0).d1
  have hst := hd0.hspos
  -- constants of the error terms
  set M : ℝ := (Nc : ℝ) * (L + C' * L + K) + Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg| with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set η' : ℝ := δ / (4 * (M + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  set η₂ : ℝ := δ / (4 * (Nc * K' + 1)) with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  have hsm := R.Dneg hγ
  have hHb : ∀ κ > 0, ∀ᶠ n in atTop, Hb * R.D n ^ (-P₀.γ) ≤ κ := fun κ hκ => by
    have := hsm.const_mul Hb
    rw [mul_zero] at this
    exact this.eventually_le_const hκ
  have hdiv : Tendsto (fun n => R.D n / 2 ^ (j + 1)) atTop atTop := R.top.atTop_div_const (by positivity)
  have hζD : ∀ᶠ n in atTop, 3 * R.D n ^ P₀.ζ ≤ R.D n / 2 ^ (j + 1) := by
    filter_upwards [rpow_small R he.ζlt (show (0:ℝ) < 1 / 3 / 2 ^ (j + 1) by positivity)] with n hn
    rw [Real.rpow_one] at hn
    calc _ ≤ 3 * (1 / 3 / 2 ^ (j + 1) * R.D n) := by gcongr
      _ = _ := by ring
  filter_upwards [hdiv.eventually_ge_atTop w₀, hcore, h17 j (le_trans (le_max_left _ _) hj), hHb c.hstar hst, hHb cH hcH, hHb cA hcA,
    hdiv.eventually_ge_atTop (16 * c.k₀ + P₀.B), R.top.eventually_ge_atTop (L₀ + 16 * c.k₀ + P₀.B), hζD,
    rpow_small R (show 2 + 20 * P₀.σ < 3 - 2 * P₀.γ by linarith [he.s1]) hη'0, log2_small R hη'0,
    terminals_small R rs hη₂0] with n hw0 hG hexp hJ1 hJ2 hJ3 hs1 hs2 hs3 her1 her2 hterm
  obtain ⟨G, hG, hglue, hbud⟩ := hG
  have hok := R.ok n
  have hOn := hRO n
  have hMe := hOkM _ _ hOn
  have hsame := hok.same
  have hD1 := R.one n
  set D := R.D n with hDdef
  set S := R.S n with hSdef
  have hD0 : 0 < D := by linarith
  have hQs : (Q n).s = D := (hQ n).1
  set a := aR S.P D with ha
  have haγ : a = D ^ (-P₀.γ) := by rw [ha]; unfold aR; rw [hsame.γ]
  have ha0 : 0 < a := by rw [haγ]; positivity
  set T := TR S.P D with hT
  have hTe : T = D ^ (3 - 2 * P₀.γ) := by
    rw [hT]; unfold TR; rw [← ha, haγ, ← Real.rpow_natCast (D ^ (-P₀.γ)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast D 3,
      ← Real.rpow_add hD0]
    congr 1; push_cast; ring
  have hTT : TT S.P ⊤ (Q n).s = T := by
    rw [hQs, hT]; unfold TT TR aR; rw [amp_top _ hok.exp.p1pos _ hD0]
  have hT0 : 0 < T := by rw [hTe]; positivity
  have hk0 : 0 ≤ c.k₀ := by
    have h1 := hd0.k0; have h2 := hd0.cPb
    have : (0:ℝ) ≤ (R.S 0).P.B := by positivity
    have : (0:ℝ) ≤ b₀ := by positivity
    linarith
  have hBR : (0 : ℝ) < P₀.B := by exact_mod_cast hBp
  -- facts about cells
  have hcell : ∀ W : Box, CellOk c D j W → Near c W ∧ (S.P.B : ℝ) ≤ W.s ∧ W.s ≤ D ∧ 0 < W.s ∧ D ^ P₀.ζ ≤ W.s := by
    have hz0 : 0 ≤ D ^ P₀.ζ := by positivity
    rintro W ⟨w1, w2, w3⟩
    refine ⟨near_of_core hd0 w1 (by linarith), by rw [hsame.B]; linarith, w3.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num))),
      by linarith, by linarith⟩
  have hD2 : D ^ 2 ≤ D ^ 2 * (1 + Real.log D) ^ 2 := by
    have := Real.log_nonneg hD1
    have : 1 ≤ (1 + Real.log D) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg D]
  have hpw : ∀ W : Box, 0 < W.s → W.s ≤ D → W.s ^ (2 + 20 * S.P.σ) ≤ D ^ (2 + 20 * P₀.σ) := fun W h0 h1 => by
    rw [hsame.σ]; exact Real.rpow_le_rpow h0.le h1 (by linarith)
  -- the root record
  have hQN : Near c (Q n) := by
    have hK : c.k₀ ≤ Kn c (Q n).s := by
      unfold Kn
      have : (0:ℝ) ≤ c.cP := le_trans (by positivity) hd0.cPb
      have : (0:ℝ) < P₀.B := hBR
      refine le_min le_rfl ?_
      rw [hQs]
      have : 16 * c.k₀ ≤ D := by
        have := hs1.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num)))
        linarith
      linarith
    obtain ⟨q1, q2, q3, q4⟩ := (hQ n).2.1
    exact ⟨q1, q2.trans hK, q3.trans hK, q4.trans hK⟩
  have hDbig : 16 * c.k₀ + P₀.B ≤ D := hs1.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num)))
  have hBQ : (S.P.B : ℝ) ≤ (Q n).s := by rw [hsame.B, hQs]; linarith
  have hratio : ∀ w ≤ D, RatioBelowv c Pal S L w := fun w hw Q' lam' v' J e r1 r2 r3 r4 r5 r6 r7 =>
    h14 S D hok (R.prior n) hOn Q' lam' v' J e r1 r2 (r3.le.trans hw) r4 r5 r6 r7
  set X := D ^ (2 + 20 * P₀.σ) with hX
  set Y := D ^ 2 * (1 + Real.log D) ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set root : Fin G.nW → ℝ := fun i => rootSum S.P (2 * S.P.h₀) (Q n) (lam n) (G.W i) (G.I i) (G.emb i) with hroot
  -- exposed cells
  have bE : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.E i) (G.rE i t) e →
      lower (S.P.p * (G.E i).vol - a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁)) (Zfree S 0 e (G.E i) (G.rE i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4, g5⟩ := hG.exposed i
    exact hexp (G.kE i) (G.E i) (G.rE i t) (G.uE i) e g1 g2 hfit (g5 t ht) g4
  -- regular cells, by (P5)
  have bU : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.U i) (G.rU i t) e →
      lower (S.P.p * (G.U i).vol - (L * (G.JU i ^ 2 * (G.U i).s ^ 3) + L * X)) (Zfree S 0 e (G.U i) (G.rU i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.regular i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := h14 S D hok (R.prior n) hOn (G.U i) (G.rU i t) (G.uU i) (G.JU i) e w1 w2 w3 hfit (g4 t ht) g2
      (g3.trans (by rw [haγ]; exact hJ1))
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left (hpw _ w4 w3) hL.le
    unfold Wc; linarith
  -- inherited cells, by Operation A
  have bV : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.V i) (G.rV i t) e →
      lower (S.P.p * (G.V i).vol - (C' * L * (G.JV i ^ 2 * (G.V i).s ^ 3) + C' * L * X + (C' * L * |C''| + |O|) * Y))
        (Zfree S 0 e (G.V i) (G.rV i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.inherited i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := hA S hok hMe (G.V i) (G.rV i t) (G.JV i) L e w1 w2 (hw0.trans g1.2.1) hfit (g4 t ht) g2 (g3.trans (by rw [haγ]; exact hJ3)) hL1
      (hratio _ w3)
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have hB1 : (1:ℝ) ≤ S.P.B := by rw [hsame.B]; exact_mod_cast hBp
    have hl0 : 0 ≤ Real.log (G.V i).s := Real.log_nonneg (hB1.trans w2)
    have hl1 : Real.log (G.V i).s ≤ Real.log D := Real.log_le_log w4 w3
    have k1 : (G.V i).s ^ 2 * (1 + Real.log (G.V i).s) ^ 2 ≤ Y := by rw [hY]; gcongr
    have k2 : (G.V i).s ^ 2 ≤ Y := le_trans (by gcongr) hD2
    have k3 : O * ((G.V i).s ^ 2 * (1 + Real.log (G.V i).s) ^ 2) ≤ |O| * Y := mul_le_mul (le_abs_self _) k1 (by positivity) (abs_nonneg _)
    have k4 : C'' * (G.V i).s ^ 2 ≤ |C''| * Y := mul_le_mul (le_abs_self _) k2 (by positivity) (abs_nonneg _)
    have k5 := hpw _ w4 w3
    have k6 : C' * L * ((G.V i).s ^ (2 + 20 * S.P.σ) + C'' * (G.V i).s ^ 2) ≤ C' * L * (X + |C''| * Y) := by gcongr
    unfold errA; linarith
  -- first-layer cells, by D.8, D.8′ and (P5)
  have bW : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.W i) (G.rW i t) e →
      lower (S.P.p * (G.W i).vol - (2 * K * (G.HW i ^ 2 * (G.W i).s ^ 3) + K * X + K * Y + K * root i + K' * (η₂ * T)))
        (Zfree S 0 e (G.W i) (G.rW i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG.raw i
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := g7 t ht
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := D17_raw_hyps hok.exp (hcl n) (by rw [hQs]; exact hD1) f5.rawFrom f6
      (by rw [hQs, hsame.ζ]; exact w5)
    have hsep : ∀ b ∈ (G.rW i t).added, ∀ r ∈ (lam n).clock, (Q n).s ^ (-(max Csep Cs)) ≤ |b.t - r| := fun b hb r hr => by
      refine le_trans ?_ (r4 b hb r hr)
      rw [hQs]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (neg_le_neg (le_max_left _ _))
    have key := hraw S D hok (R.prior n) hOn hMe (2 * S.P.h₀) 2 (Q n) (G.W i) (lam n) (G.rW i t) (G.I i) (G.uW i) (G.HW i) (G.HW i)
      (G.HW i) S.P.ζ (2 * (Q n).s ^ (-10 * S.P.σ) * TT S.P ⊤ (Q n).s) (TT S.P ⊤ (Q n).s) e
      (by linarith [hok.d1.h0pos]) le_rfl (by norm_num) le_rfl (by rw [hQs]; linarith) (by rw [hQs]; exact w3) hQs.le hQN w1 w2
      (by have q1 := hd0.k0; rw [(R.ok 0).same.B] at q1; have q2 := g1.2.1; have q3 := hd0.cPb; have q4 : (0:ℝ) ≤ b₀ := by positivity
          rw [hrs]; linarith)
      hfit g5 (Or.inl rfl) r1 (by rw [hQs] at r1 ⊢; positivity) r2 f5.rawFrom r3 hsep
      ⟨by have q1 := hd0.k0; rw [(R.ok 0).same.B] at q1; have q2 := g1.2.1; have q3 := hd0.cPb; have q4 : (0:ℝ) < b₀ := by norm_num [b₀]
          rw [hrs]; linarith, by rw [hQs, hsame.ζ]; exact hs3.trans g1.2.1, f7⟩ r5
      ⟨f1, f4, f2, f3, g6, r6⟩ g2 g3 (g4.trans (by rw [haγ]; exact hJ2)) (fun f hf _ => g2 f hf) (fun f hf _ => g2 f hf)
    refine le_trans ?_ key
    rw [EReal.coe_le_coe_iff]
    have hbv := badVol_le hok.d1 (hcl n) hBQ f5 fun T₁ T₂ a1 a2 a3 a4 a5 => (hG.inj i i T₁ T₂ a1 a2 a3 a4 a5).2
    have hbv0 : 0 ≤ badVol S.P (2 * S.P.h₀) (G.W i) (G.rW i t) (G.I i) := by
      unfold badVol
      exact Finset.sum_nonneg fun T' _ => by have : 0 ≤ T'.width (G.W i) := by { unfold Tile.width; positivity }
                                             positivity
    rw [hTT, hQs, hTe] at hbv
    rw [hsame.σ] at hbv
    have hte := hterm _ hbv0 hbv
    rw [rawSum_eq f5, hTT, hQs, hsame.σ, hsame.ζ, hTe]
    have k2 : (G.W i).s ^ 2 ≤ Y := le_trans (by gcongr) hD2
    have k5 := hpw _ w4 w3
    rw [hsame.σ] at k5
    have k6 := mul_le_mul_of_nonneg_left hte hK'
    have k7 : K * ((G.W i).s ^ 2 + (G.W i).s ^ (2 + 20 * P₀.σ)) ≤ K * (Y + X) := by gcongr
    simp only [hroot]
    linarith
  have hfin := hglue _ _ _ _ fun t ht => ⟨bE t ht, bU t ht, bV t ht, bW t ht⟩
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff]
  -- accounting
  obtain ⟨t₀, ht₀⟩ := hG.ne
  have hroots : ∑ i, root i ≤ A₅ * (2 : ℝ) ^ (-(P₀.σ * j)) * T := by
    have := rawSum_total hok.exp hok.d1 (hcl n) hBQ j G.W (fun i => G.rW i t₀) G.I G.emb
      (fun i => ((hG.raw i).2.2.2.2.2.2 t₀ ht₀).2.2.2.2.1) hG.inj fun i => by
        obtain ⟨g1, -⟩ := hG.raw i
        rw [hQs]
        exact ⟨(hcell _ g1).2.2.2.1.le, g1.2.2⟩
    rw [hTT, hsame.σ] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    exact (rawSum_eq ((hG.raw i).2.2.2.2.2.2 t₀ ht₀).2.2.2.2.1).symm
  have hKr : K * ∑ i, root i ≤ δ / 4 * T := by
    calc K * ∑ i, root i ≤ K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j)) * T) := by gcongr
      _ = K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j))) * T := by ring
      _ ≤ _ := by gcongr; exact hj₂ j (le_trans (le_max_right _ _) hj)
  have hcard := hG.card
  have cU : (G.nU : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nU ≤ Nc)
  have cV : (G.nV : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nV ≤ Nc)
  have cW : (G.nW : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nW ≤ Nc)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hvol := congrArg (S.P.p * ·) hG.vol
  simp only [mul_add] at hvol
  have hbud' : ∑ i, a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁) +
      Λ * (∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 + ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 + ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3) ≤ C₁ * T := hbud
  have hX1 : X ≤ η' * T := by rw [hTe]; exact her1
  have hY1 : Y ≤ η' * T := by rw [hTe]; exact her2
  have sU : 0 ≤ ∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.regular i).1).2.2.2.1; positivity
  have sV : 0 ≤ ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.inherited i).1).2.2.2.1; positivity
  have sW : 0 ≤ ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.raw i).1).2.2.2.1; positivity
  set aU := ∑ i, G.JU i ^ 2 * (G.U i).s ^ 3
  set aV := ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3
  set aW := ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3
  have hCL : 0 < C' * L := by positivity
  have m1 : L * aU + C' * L * aV + 2 * K * aW ≤ Λ * (aU + aV + aW) := by
    rw [hΛ]
    have := mul_nonneg hL.le sV; have := mul_nonneg hL.le sW
    have := mul_nonneg hCL.le sU; have := mul_nonneg hCL.le sW
    have := mul_nonneg hK sU; have := mul_nonneg hK sV
    nlinarith
  have m2 : (G.nU : ℝ) * (L * X) + G.nV * (C' * L * X) + G.nW * (K * X) ≤ Nc * (L + C' * L + K) * X := by
    calc _ ≤ (Nc : ℝ) * (L * X) + Nc * (C' * L * X) + Nc * (K * X) := by gcongr
      _ = _ := by ring
  have m3 : (G.nV : ℝ) * ((C' * L * |C''| + |O|) * Y) + G.nW * (K * Y) + Eg * Y ≤
      (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * Y := by
    calc _ ≤ (Nc : ℝ) * ((C' * L * |C''| + |O|) * Y) + Nc * (K * Y) + |Eg| * Y := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have m4 : Nc * (L + C' * L + K) * X + (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * Y ≤ δ / 4 * T := by
    calc _ ≤ Nc * (L + C' * L + K) * (η' * T) + (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * (η' * T) := by gcongr
      _ = M * η' * T := by rw [hM]; ring
      _ ≤ _ := by
        gcongr
        rw [hη', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have m5 : (G.nW : ℝ) * (K' * (η₂ * T)) ≤ δ / 4 * T := by
    calc _ ≤ (Nc : ℝ) * (K' * (η₂ * T)) := by gcongr
      _ = Nc * K' * η₂ * T := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ (Nc : ℝ) * K' := by positivity
        rw [hη₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hCT : C * T = C₁ * T + δ * T := by rw [hδ]; ring
  have hδT : 0 ≤ δ * T := by positivity
  have e1 : δ / 4 * T = δ * T / 4 := by ring
  linarith



#print axioms D8'v_of
#print axioms D_17g_of1
end FH.X
