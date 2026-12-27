/-
FH.DX_D19: Theorem D.19 (line 3485) from the repaired Theorem D.17 (`DR.D_17g`), Lemma D.18, Lemma D.16(i), E.15(7) and `Core_placement`,
with the statement `DR.D_19g`; then with D.17 replaced by its citations. The proof is that of `FH.D_Cite` with the new hypotheses discharged:
the added pins are no caps, and validity of the exterior reads only the end words, which pins do not change.
-/
import FH.DX_Stmt
import FH.D_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- D.18 (line 3472) with a measurable potential and a valid exterior; otherwise as `D_18` -/
def D_18v (P₀ : Params) (c : DConst) : Prop := ∃ C : ℝ, ∀ (S : State), StateOk P₀ c S → DR.MeasOk S.Φ →
  ∀ (Csep : ℝ) (Hact : ℝ≥0∞), Hact ≠ ⊤ →
  ∀ (Q : Box) (lam : Record) (ext : Ext) (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ),
    1 ≤ Q.s → (∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1) → ext.ok Q lam →
    PinSlots S.P Csep Q lam u f s → ∀ m : ℝ,
    (∀ t ∈ slotSet Csep Q s, lower m (Zfree S 0 ext Q (addPins lam u f t))) →
    lower (N * Real.log (Real.sqrt 2 * gOf Hact * S.P.τ * Q.s ^ (-Csep)) - C * S.P.ε₀ * N + m)
      (Zcirc S.P (gOf Hact) 0 (PhiOn S.Φ Q ext) Q lam)

/-- D.16(i) (line 3379) along runs with the side condition `Ok` -/
def D_16_ig (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (cper C₃ Cq : ℝ) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∃ j₀, (∀ j ≥ j₀, (∀ z, cper * V3_D.sq z ≤ qj j z ∧ qj j z ≤ C₃ * V3_D.sq z ∧ qj j z ≤ Cq * V3_D.sq z ∧
      qj j z ≤ qj (j + 1) z) ∧ ConvexOn ℝ Set.univ (qj j)) ∧
    ConvexOn ℝ Set.univ q ∧ (∀ z, cper * V3_D.sq z ≤ q z ∧ q z ≤ C₃ * V3_D.sq z ∧ q z ≤ Cq * V3_D.sq z) ∧
    ∀ r > 0, ∀ ε > 0, ∃ j₁, ∀ j ≥ j₁, ∀ z, V3_D.sq z ≤ r → |qj j z - q z| ≤ ε

theorem capsNear_addPins {Q : Box} {lam : Record} (h : CapsNear Q lam) {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face)
    (t : Fin N → ℝ) : CapsNear Q (addPins lam u f t) := by
  intro a ha hk
  rw [addPins_acts, List.mem_append] at ha
  rcases ha with ha | ha
  · exact h a ha hk
  · obtain ⟨i, rfl⟩ := mem_pinList u f t ha
    exact absurd hk (by simp)

set_option maxHeartbeats 2000000 in
/-- **Theorem D.19 from its citations.** -/
theorem D_19g_of_citations {cper C₃ Cq : ℝ} (hcper : 0 < cper) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (h157 : E_15_7)
    (h18 : D_18v P₀ c) (h17 : DR.D_17g A P₀ c Ok) (hcore : Core_placement P₀ c) : DR.D_19g A P₀ c Ok := by
  intro R hOk qj q hq H Hact lm Q lam ext l hH hlm hlam hQ hadm' hflux
  have hcaps : ∀ n, CapsNear (Q n) (lam n) := fun n => (hadm' n).2.2
  have hadm : ∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Admitted (R.S n).P (H n) (Q n) (lam n) :=
    fun n => ⟨(hadm' n).1, (hadm' n).2.1⟩
  have he := R.exp
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hle : ∀ n, Hact n ≤ H n := by
    intro n
    rcases (hH n).2.2 with h | h
    · exact h.2.2
    · exact absurd h.1 (hH n).1
  have hHa : ∀ n, Hact n ≠ ⊤ := fun n => ne_top_of_le_ne_top (hH n).1 (hle n)
  have hamp := amp_eventually R H Hact hlm hle hlam
  intro C hC
  have hQ' : ∀ n, (Q n).s = R.D n ∧ (Q n).IsCube := fun n => ⟨(hQ n).1, (hQ n).2.1⟩
  have hE1 : E1 q := by
    obtain ⟨_, _, h1, h2, _⟩ := h16 R hOk qj q hq
    exact ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩
  obtain ⟨J, j₀, r, hJ, hN, hrs, hsig, hcost⟩ := h157 q hE1 l (E14_limit R Q lam H l hQ' hadm hamp hflux) lm hlm C hC
  -- normalisation
  set x : ℕ → ℝ := fun n => R.D n ^ (-P₀.γ) * R.D n ^ 2 with hx
  have hD0 : ∀ n, 0 < R.D n := fun n => by linarith [R.one n]
  have hxpos : ∀ n, 0 < x n := fun n => by have := hD0 n; positivity
  have hxT : Tendsto x atTop atTop := by
    refine (R.Dpow (show 0 < 2 - P₀.γ by linarith [he.γhalf])).congr fun n => ?_
    simp only [hx]
    rw [show 2 - P₀.γ = -P₀.γ + 2 by ring, Real.rpow_add (hD0 n), Real.rpow_two]
  have hampx : ∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) * R.D n ^ 2 = x n := by
    filter_upwards [hamp] with n hn; rw [hn, (R.ok n).same.γ]
  have hfl : ∀ T, TileIdx T → Tendsto (fun n => flux (R.S n).P (Q n) (lam n) T / x n) atTop (𝓝 (l T)) := by
    intro T hT
    refine (hflux T hT).congr' ?_
    filter_upwards [hampx] with n hn; rw [hn]
  have hm : Tendsto (fun n => (netCount (Q n) (lam n) : ℝ) / x n) atTop (𝓝 (∑ A ∈ tilesAt j₀, r A)) := by
    rw [hrs]
    have h1 : Tendsto (fun n => ∑ T ∈ tilesAt 0, flux (R.S n).P (Q n) (lam n) T / x n) atTop (𝓝 (tot l)) :=
      tendsto_finset_sum _ fun T hT => hfl T (by obtain ⟨h0, h⟩ := mem_tilesAt_D.1 hT; rw [TileIdx, h0]; exact h)
    refine h1.congr fun n => ?_
    rw [← Finset.sum_div, net_eq_sum_flux (hadm n).2.1 (hadm n).2.2.1]
  have hne : (tilesAt j₀).Nonempty := ⟨⟨.tlo, j₀, 0, 0⟩, mem_tilesAt_D.2 ⟨rfl, by positivity, by positivity⟩⟩
  obtain ⟨nA, sg, hsg, hsum, hsgT, hnT, htot⟩ := exists_counts hne r _ x hxT hm
  -- a bound for the counts
  set K : ℝ := ∑ A ∈ tilesAt j₀, |r A| + 1 with hKdef
  have hKs : 0 ≤ ∑ A ∈ tilesAt j₀, |r A| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK0 : 0 < K := by linarith
  have hK : ∀ᶠ n in atTop, ∀ A ∈ tilesAt j₀, (nA n A : ℝ) ≤ K * (R.D n ^ (-P₀.γ) * R.D n ^ 2) := by
    rw [Finset.eventually_all]
    intro A hA
    have : |r A| < K := by
      have := Finset.single_le_sum (f := fun A => |r A|) (fun _ _ => abs_nonneg _) hA
      simp only at this; linarith
    filter_upwards [(hnT A hA).eventually_le_const this] with n hn
    rwa [div_le_iff₀ (hxpos n)] at hn
  have hgood := goodPins_eventually hcore R Q lam H hQ' hadm hamp j₀ nA sg hsg hsum hK0 hK
  set A₅ := A5of (6 * 16 ^ j₀ * K)
  -- total number of pins
  set Ntot : ℕ → ℕ := fun n => ∑ A ∈ tilesAt j₀, nA n A with hNtot
  have hNT : Tendsto (fun n => (Ntot n : ℝ) / x n) atTop (𝓝 (∑ A ∈ tilesAt j₀, |r A|)) := by
    refine (tendsto_finset_sum _ fun A hA => hnT A hA).congr fun n => ?_
    simp only [hNtot]; push_cast; rw [Finset.sum_div]
  have hNK : ∀ᶠ n in atTop, (Ntot n : ℝ) ≤ K * x n := by
    filter_upwards [hNT.eventually_le_const (show ∑ A ∈ tilesAt j₀, |r A| < K by linarith)] with n hn
    rwa [div_le_iff₀ (hxpos n)] at hn
  -- splitting of the cost
  have hsplit : ∃ C₁ L : ℝ, costI q J < ENNReal.ofReal C₁ ∧ C₁ + L < C ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      (Hact n).toReal * ((Ntot n : ℝ) - mAbs (Q n) (lam n)) ≤ (L + ε) * (x n * (R.D n ^ (-P₀.γ) * R.D n)) := by
    by_cases hlt : lm = ⊤
    · rw [if_pos hlt, add_zero] at hcost
      obtain ⟨C₁, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcost
      have h3 : C₁ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ‹_›).1 h2
      refine ⟨C₁, 0, h1, by linarith, fun ε hε => ?_⟩
      have hs' : (∀ A ∈ tilesAt j₀, 0 ≤ r A) ∨ (∀ A ∈ tilesAt j₀, r A ≤ 0) := by
        rcases hsig hlt with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      filter_upwards [htot hs'] with n hn
      have : (Ntot n : ℝ) = mAbs (Q n) (lam n) := by unfold mAbs; exact_mod_cast hn
      rw [this, sub_self, mul_zero]
      have := hxpos n; have := hD0 n; positivity
    · rw [if_neg hlt] at hcost
      have hΔ : 0 ≤ ∑ A ∈ tilesAt j₀, |r A| - |tot l| := by
        rw [← hrs]; linarith [Finset.abs_sum_le_sum_abs r (tilesAt j₀)]
      set Δ := ∑ A ∈ tilesAt j₀, |r A| - |tot l| with hΔd
      have hcT : costI q J ≠ ⊤ := ne_top_of_le_ne_top hcost.ne_top le_self_add
      have hC0 : 0 < C := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (zero_le _) hcost)
      have h1 : (costI q J).toReal + lm.toReal * Δ < C := by
        have h2 := (ENNReal.toReal_lt_toReal hcost.ne_top ENNReal.ofReal_ne_top).2 hcost
        rwa [ENNReal.toReal_add hcT (ENNReal.mul_ne_top hlt ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hΔ, ENNReal.toReal_ofReal hC0.le] at h2
      refine ⟨(costI q J).toReal + (C - ((costI q J).toReal + lm.toReal * Δ)) / 2, lm.toReal * Δ, ?_, by linarith, ?_⟩
      · rw [← ENNReal.ofReal_toReal hcT]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (by
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
      · intro ε hε
        have h2 : Tendsto (fun n => (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal *
            ((Ntot n : ℝ) / x n - |(netCount (Q n) (lam n) : ℝ) / x n|)) atTop (𝓝 (lm.toReal * Δ)) := by
          have := hm.abs
          rw [hrs] at this
          exact ((ENNReal.tendsto_toReal hlt).comp hlam).mul (hNT.sub this)
        filter_upwards [h2.eventually_le_const (show lm.toReal * Δ < lm.toReal * Δ + ε by linarith), hamp] with n hn ha
        have hd := hD0 n
        have hxn := hxpos n
        have hap : 0 < R.D n ^ (-P₀.γ) * R.D n := by positivity
        rw [(R.ok n).same.γ] at ha
        have e : (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal = (Hact n).toReal / (R.D n ^ (-P₀.γ) * R.D n) := by
          unfold lamD; rw [ha, ENNReal.toReal_div, ENNReal.toReal_ofReal hap.le]
        rw [e, abs_div, abs_of_pos hxn, ← sub_div, div_mul_div_comm, div_le_iff₀ (by positivity)] at hn
        unfold mAbs
        linarith
  obtain ⟨C₁, L, hC₁, hCL, hLT⟩ := hsplit
  -- the subsequence on which the pins exist, and the worst times
  obtain ⟨k, hk⟩ := eventually_atTop.1 hgood
  have hφ : Tendsto (fun n => n + k) atTop atTop := tendsto_add_atTop_nat k
  have hg' : ∀ n, _ := fun n => hk (n + k) (by omega)
  choose N u f s hG using hg'
  classical
  set bad : ∀ n, (Fin (N n) → ℝ) → Prop := fun n t => ¬ lower ((R.S (n + k)).P.p * (Q (n + k)).vol -
    C₁ * TR (R.S (n + k)).P (R.D (n + k))) (Zfree (R.S (n + k)) 0 (ext (n + k)) (Q (n + k))
      (addPins (lam (n + k)) (u n) (f n) t)) with hbad
  have hts : ∀ n, ∃ t ∈ slotSet c.Csep (Q (n + k)) (s n), (∃ t' ∈ slotSet c.Csep (Q (n + k)) (s n), bad n t') → bad n t := by
    intro n
    by_cases h : ∃ t' ∈ slotSet c.Csep (Q (n + k)) (s n), bad n t'
    · obtain ⟨t', h1, h2⟩ := h; exact ⟨t', h1, fun _ => h2⟩
    · exact ⟨s n, self_mem_slotSet (by rw [(hQ _).1]; exact (hD0 _).le) _, fun h' => absurd h' h⟩
  choose t ht htb using hts
  have hfit : ∀ n (t : Fin (N n) → ℝ), (ext (n + k)).ok (Q (n + k)) (addPins (lam (n + k)) (u n) (f n) t) := by
    intro n t
    have := (hQ (n + k)).2.2
    cases he : ext (n + k) with
    | open_ => trivial
    | cond h => rw [he] at this; exact ⟨⟨this.1.out, this.1.lo⟩, this.2⟩
  have hk0 : (128 : ℝ) ≤ c.k₀ := by
    have h := (R.ok 0).d1
    have h1 := h.cPb
    have h2 := h.k0
    have : (0 : ℝ) ≤ (R.S 0).P.B := by positivity
    norm_num [b₀] at h1
    linarith
  have hD17 := h17 (R.sub _ hφ) (fun n => hOk (n + k)) qj q (hq.sub hφ) (fun n => Q (n + k))
    (fun n => addPins (lam (n + k)) (u n) (f n) (t n)) (fun n => ext (n + k)) A₅ c.Csep (fun T => l T - dyad j₀ r T)
    (fun n => ⟨(hQ _).1, by
      obtain ⟨h1, h2, h3, h4⟩ := (hQ (n + k)).2.1
      have h5 : |((Q (n + k)).L1 : ℝ) - (Q (n + k)).s| ≤ c.k₀ := h3.trans (by norm_num [b₀]; linarith)
      exact ⟨h1, h5, by rw [← h2]; exact h5, by rw [h4, sub_self, abs_zero]; linarith⟩, hfit n _⟩)
    (fun n => ⟨(hG n).cls _ (ht n), capsNear_addPins (hcaps (n + k)) _ _ _⟩) ?_ ?_ C₁ ?_
  rotate_left
  · -- limit fluxes of the adjusted record
    intro T hT
    have h1 := (hfl T hT).comp hφ
    have hBpos : 0 < P₀.B := by
      obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
      rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
    obtain ⟨D₁, hD₁⟩ := lastLevel_tendsto hBpos T.j
    have h2 := (dyad_tendsto (r := fun n A => ((sg n A * nA n A : ℤ) : ℝ) / x n) hsgT hT).comp hφ
    have h3 : Tendsto (fun n => (x (n + k))⁻¹) atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hxT).comp hφ
    have h4 : Tendsto (fun n => (sumDn (pinsOn (u n) (f n) (t n) (Q (n + k)) T) : ℝ) / x (n + k)) atTop
        (𝓝 (dyad j₀ r T)) := by
      rw [← tendsto_sub_nhds_zero_iff] at h2 ⊢
      have h5 : Tendsto (fun n => (sumDn (pinsOn (u n) (f n) (t n) (Q (n + k)) T) : ℝ) / x (n + k) -
          dyad j₀ (fun A => ((sg (n + k) A * nA (n + k) A : ℤ) : ℝ) / x (n + k)) T) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hφ.eventually (R.top.eventually_ge_atTop D₁)] with n hn
        have hmem : T ∈ allTiles (R.S (n + k)).P.B (Q (n + k)) := by
          unfold allTiles
          refine Finset.mem_biUnion.2 ⟨T.j, Finset.mem_range.2 ?_, mem_tilesAt_D.2 ⟨rfl, hT⟩⟩
          have := hD₁ (Q (n + k)) (by rw [(hQ _).1]; exact hn)
          rw [(R.ok _).same.B]; omega
        have h6 := (hG n).sgn _ (ht n) T hmem
        rw [dyad_div, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hxpos _), div_eq_mul_inv]
        have := inv_pos.2 (hxpos (n + k))
        calc _ ≤ 1 * (x (n + k))⁻¹ := by gcongr
          _ = _ := one_mul _
      have := h5.add h2
      rw [add_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp]; ring
    refine (h1.sub h4).congr fun n => ?_
    simp only [Function.comp, Run.sub, aR, hx, flux_addPins, (R.ok (n + k)).same.γ]
    rw [sub_div]
  · -- total
    have h1 : tot (fun T => l T - dyad j₀ r T) = tot l - tot (dyad j₀ r) := by unfold tot; rw [Finset.sum_sub_distrib]
    rw [h1, tot_dyad, hrs, sub_self]
  · exact lt_of_le_of_lt (iInf₂_le J ⟨hJ, hN⟩) hC₁
  -- conclusion
  obtain ⟨C18, h18⟩ := h18
  set τ' : ℝ := Real.log (Real.sqrt 2 * P₀.τ) with hτ'
  set η : ℝ := (C - (C₁ + L)) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hall : ∀ᶠ n in atTop, ∀ t ∈ slotSet c.Csep (Q (n + k)) (s n), ¬ bad n t := by
    filter_upwards [hD17] with n hn t' ht' hb
    exact htb n ⟨t', ht', hb⟩ hn
  have hmain : ∀ᶠ n in atTop, lower ((R.S (n + k)).P.p * (Q (n + k)).vol - C * TT (R.S (n + k)).P (H (n + k)) (R.D (n + k)) -
      (Hact (n + k)).toReal * mAbs (Q (n + k)) (lam (n + k)))
      (Zcirc (R.S (n + k)).P (gOf (Hact (n + k))) 0 (PhiOn (R.S (n + k)).Φ (Q (n + k)) (ext (n + k))) (Q (n + k)) (lam (n + k))) := by
    filter_upwards [hall, hφ.eventually (hLT η hη0), hφ.eventually hamp, hφ.eventually hNK,
      hφ.eventually (log_small (g := P₀.γ) (by linarith [he.γhalf]) R |c.Csep| (|τ'| + |C18|) (show 0 < η / K by positivity))]
      with n h1 h2 h3 h4 h5
    set n' := n + k
    have hsame := (R.ok n').same
    have hd := hD0 n'
    have hgg := (hG n)
    have h6 := h18 (R.S n') (R.ok n') (hOkM _ _ (hOk n')) c.Csep (Hact n') (hHa n') (Q n') (lam n') (ext n') (N n) (u n) (f n) (s n)
      (by rw [(hQ n').1]; exact R.one n')
      (fun a ha => ⟨((hadm n').2.1 a ha).1, ((hadm n').2.1 a ha).2.1, ((hadm n').2.1 a ha).2.2.1⟩) (hQ n').2.2 hgg.sl
      ((R.S n').P.p * (Q n').vol - C₁ * TR (R.S n').P (R.D n')) (fun t' ht' => not_not.1 (h1 t' ht'))
    refine le_trans ?_ h6
    rw [EReal.coe_le_coe_iff]
    have hNn : (N n : ℝ) = Ntot n' := by exact_mod_cast hgg.num
    have hT1 : TT (R.S n').P (H n') (R.D n') = x n' * (R.D n' ^ (-P₀.γ) * R.D n') := by
      unfold TT; rw [h3, hsame.γ]; simp only [hx]; ring
    have hT2 : TR (R.S n').P (R.D n') = x n' * (R.D n' ^ (-P₀.γ) * R.D n') := by
      unfold TR aR; rw [hsame.γ]; simp only [hx]; ring
    have hlog : Real.log (Real.sqrt 2 * gOf (Hact n') * (R.S n').P.τ * (Q n').s ^ (-c.Csep)) =
        τ' - (Hact n').toReal - c.Csep * Real.log (R.D n') := by
      have hg : gOf (Hact n') = Real.exp (-(Hact n').toReal) := by unfold gOf; rw [if_neg (hHa n')]
      have h2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hτ := P₀.hτ
      rw [hg, hsame.τ, (hQ n').1, show Real.sqrt 2 * Real.exp (-(Hact n').toReal) * P₀.τ * R.D n' ^ (-c.Csep) =
        (Real.sqrt 2 * P₀.τ) * Real.exp (-(Hact n').toReal) * R.D n' ^ (-c.Csep) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_rpow hd]
      ring
    rw [hlog, hT1, hT2, hNn]
    set X := x n' * (R.D n' ^ (-P₀.γ) * R.D n') with hX
    set NN : ℝ := (Ntot n' : ℝ) with hNN
    have hNN0 : 0 ≤ NN := by positivity
    have hld : 0 ≤ Real.log (R.D n') := Real.log_nonneg (R.one n')
    have he0 := (R.ok n').eps
    have he1 := (R.ok n').pot.small
    have b1 : NN * (|c.Csep| * Real.log (R.D n') + (|τ'| + |C18|)) ≤ η * X := by
      calc _ ≤ (K * x n') * (η / K * (R.D n' ^ (-P₀.γ) * R.D n')) := by
            have := hxpos n'
            exact mul_le_mul h4 h5 (by positivity) (by positivity)
        _ = η * X := by rw [hX]; field_simp
    have b2 : -(NN * (|c.Csep| * Real.log (R.D n') + (|τ'| + |C18|))) ≤
        NN * (τ' - c.Csep * Real.log (R.D n')) - C18 * (R.S n').P.ε₀ * NN := by
      have c1 : c.Csep * Real.log (R.D n') ≤ |c.Csep| * Real.log (R.D n') := by gcongr; exact le_abs_self _
      have c2 := neg_abs_le τ'
      have c3 : C18 * (R.S n').P.ε₀ ≤ |C18| := by
        calc C18 * (R.S n').P.ε₀ ≤ |C18| * (R.S n').P.ε₀ := by gcongr; exact le_abs_self _
          _ ≤ |C18| * 1 := by gcongr
          _ = _ := mul_one _
      nlinarith
    have b3 : (Hact n').toReal * (NN - mAbs (Q n') (lam n')) ≤ (L + η) * X := h2
    have b4 : C₁ + L + 2 * η = C := by rw [hη]; ring
    have b5 : C * X = C₁ * X + L * X + η * X + η * X := by rw [← b4]; ring
    nlinarith
  exact (eventually_atTop.1 hmain).elim fun a ha => eventually_atTop.2 ⟨a + k, fun n hn => by
    have := ha (n - k) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this⟩


/-- Theorem D.19 with D.17 replaced by its citations in the repaired forms -/
theorem D_19g_of_all {cper C₃ Cq : ℝ} (hcper : 0 < cper) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ)
    (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (h157 : E_15_7) (h18 : D_18v P₀ c) (h14 : DR.D_14g A P₀ c Pal Ok)
    (h17 : DR.D_17''g A P₀ c Pal Ok) (h8 : DR.D_8'v P₀ c Pal) (hA : DR.OpA'v P₀ c Pal) (hgrid : DR.Core_grid17v A P₀ c Pal Ok)
    (hpl : Core_placement P₀ c) : DR.D_19g A P₀ c Ok :=
  D_19g_of_citations hcper hOkM h16 h157 h18 (DR.D_17v_of_citations hOkM h14 h17 h8 hA hgrid) hpl

#print axioms D_19g_of_citations
#print axioms D_19g_of_all
end FH
