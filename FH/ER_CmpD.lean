/-
FH.ER_CmpD: the Part E statements imply the versions used in Part D.
* `D_E_15_5`: `FH.E_15_5 q l` for every additive `l`, outright (no analytic input);
* `D_E_15_7`: `FH.E_15_7` from `E13fun` (E.13, functional of a limit system) and `E_15_7`.
-/
import FH.D_CiteLib
import FH.D_Stmt1
import FH.ER_CmpBase
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

theorem cube_eq : FH.cube = Q := by ext x; simp [FH.cube, Q, Set.mem_pi]
theorem work_eq (J : V → V) (f : V → ℝ) : FH.workOf J f = ip Q J (grad f) := by unfold FH.workOf ip dot grad; rw [cube_eq]
theorem L2_eq (J : V → V) : FH.L2 J ↔ L2v Q J := by unfold FH.L2 L2v; rw [cube_eq]; rfl
theorem qstar_eq (q : V → ℝ) : FH.qstar q = conj q := by
  funext v; unfold FH.qstar conj; exact iSup_congr fun z => by rw [show FH.dot3_D z v = dot v z from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
theorem costI_eq (q : V → ℝ) (J : V → V) : FH.costI q J = cost q J := by unfold FH.costI cost; rw [cube_eq, qstar_eq]; rfl
theorem femb (a : Face) (p : P2) : FH.faceEmb (fc a) (p 0, p 1) = fpt a p := by
  obtain ⟨i, b⟩ := a
  funext k
  fin_cases i <;> cases b <;> fin_cases k <;> rfl
theorem tmean_eq (f : V → ℝ) {j : ℕ} (P : Dy j) : FH.tmean_D f (tl P) = tme f P := by
  unfold FH.tmean_D tme tint
  congr 1
  have h := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × ℝ => f (FH.faceEmb (fc P.1) p)) (FH.unitSq (tl P))
  have e : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' FH.unitSq (tl P) = tile P := by
    ext p
    simp only [Set.mem_preimage, FH.unitSq, tile, Set.mem_prod, Set.mem_Ico, Set.mem_setOf_eq, Fin.forall_fin_two]
    rfl
  rw [e] at h
  exact h.symm.trans (setIntegral_congr_fun (meas_tile P) fun p _ => congrArg f (femb P.1 p))
theorem pair_eq (l : FH.Tile → ℝ) (f : V → ℝ) (j : ℕ) : FH.pairJ l f j = pairJ (toF l) j f := by
  unfold FH.pairJ; rw [sum_ta, pairJ_eq]; exact Finset.sum_congr rfl fun P _ => by rw [tmean_eq]; rfl
theorem tot_eq (l : FH.Tile → ℝ) : FH.tot l = tot (toF l) := by unfold FH.tot; rw [sum_ta]; rfl
theorem add_eq {l : FH.Tile → ℝ} (h : FH.Additive l) : Additive (toF l) := fun j P => by
  have h1 := h (tl P) (tl_vld P)
  exact h1.trans (sum_children P l).symm
theorem E14_eq {l : FH.Tile → ℝ} {α A : ℝ} (h : ∀ J : ℕ, ∑ j ∈ Finset.range J, (2 : ℝ) ^ (α * j) * ∑ T ∈ FH.tilesAt j, 2 ^ j * l T ^ 2 ≤ A) : E14 α A (toF l) := fun J => by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h J); rw [sum_ta]; rfl

/-- **D's E.15(5)** holds for every additive system; `q` is arbitrary. -/
theorem D_E_15_5 (q : V → ℝ) {l : FH.Tile → ℝ} (hl : FH.Additive l) : FH.E_15_5 q l := by
  intro h0
  apply le_antisymm
  · unfold FH.Clam
    refine le_iInf fun J => le_iInf fun νp => le_iInf fun νm => le_iInf fun h => ?_
    obtain ⟨⟨hJ, fp, fm, hp, hm, hf⟩, hs⟩ := h
    have hz := (hs rfl).2.2 h0
    have h1 := hf one smooth_one
    simp only [work_eq, ip_grad_one] at h1
    have h2 : FH.pairJ l one = fun _ => 0 := funext fun j => by rw [pair_eq, pairJ_one (add_eq hl), ← tot_eq, h0]
    rw [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simp only [one, integral_const, smul_eq_mul, mul_one, zero_add, Measure.real] at h3
    have hz' : νp = 0 ∧ νm = 0 := by
      rcases hz with hz | hz
      · subst hz
        refine ⟨rfl, ?_⟩
        simp at h3
        exact Measure.measure_univ_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h3).resolve_right (measure_ne_top _ _))
      · subst hz
        refine ⟨?_, rfl⟩
        simp at h3
        exact Measure.measure_univ_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h3).resolve_right (measure_ne_top _ _))
    obtain ⟨rfl, rfl⟩ := hz'
    unfold FH.Cmin
    refine iInf_le_of_le J (iInf_le_of_le ⟨hJ, fun f hf' => ?_⟩ (le_add_of_nonneg_right (zero_le _)))
    have := hf f hf'; simpa using this
  · unfold FH.Cmin
    refine le_iInf fun J => le_iInf fun h => ?_
    unfold FH.Clam
    refine iInf_le_of_le J (iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le ⟨⟨h.1, inferInstance, inferInstance, by simp, by simp, fun f hf => ?_⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩ ?_)))
    · simpa using h.2 f hf
    · simp

/-! ## E.15(7) -/
theorem tint_children {f : V → ℝ} (hf : Continuous f) {j : ℕ} (P : Dy j) : tint f P = ∑ P' : Dy (j + 1), if par P' = P then tint f P' else 0 := by
  classical
  have h1 : tint f P = ∑' P' : {P' : Dy (j + 1) // par P' = P}, ∫ p in tile P'.1, f (fpt P.1 p) := by
    unfold tint; rw [tile_children P, integral_iUnion (fun P' => meas_tile _) (children_disj P) (by rw [← tile_children P]; exact face_int' hf P.1 (tile_sub P))]
  rw [h1, tsum_fintype, ← Finset.sum_filter]
  have h2 : ∀ P' : {P' : Dy (j + 1) // par P' = P}, ∫ p in tile P'.1, f (fpt P.1 p) = tint f P'.1 := fun P' => by
    unfold tint; rw [show P'.1.1 = P.1 from congrArg Prod.fst P'.2]
  simp only [h2]
  exact (Finset.sum_subtype (Finset.univ.filter fun P' : Dy (j + 1) => par P' = P) (fun x => by simp) fun P' => tint f P').symm
/-- the ancestor at level `j₀`, as a tile of `Core` -/
def anc (j₀ : ℕ) (T : FH.Tile) : FH.Tile := ⟨T.f, j₀, T.k1 / 2 ^ (T.j - j₀), T.k2 / 2 ^ (T.j - j₀)⟩
theorem anc_par {j₀ j : ℕ} (h : j₀ ≤ j) (P' : Dy (j + 1)) : anc j₀ (tl P') = anc j₀ (tl (par P')) := by
  have e : j + 1 - j₀ = (j - j₀) + 1 := by omega
  have key : ∀ k : ℕ, k / 2 ^ (j + 1 - j₀) = k / 2 / 2 ^ (j - j₀) := fun k => by rw [e, pow_succ, mul_comm, Nat.div_div_eq_div_mul]
  unfold anc tl par; simp only [key]
/-- the system of a tile density pairs to the density at all levels `≥ j₀` -/
theorem pair_dyad {f : V → ℝ} (hf : Continuous f) {j₀ : ℕ} (r : Dy j₀ → ℝ) (R : FH.Tile → ℝ) (hR : ∀ P : Dy j₀, R (tl P) = r P / 4 ^ j₀) (n : ℕ) :
    FH.pairJ (FH.dyad j₀ R) f (j₀ + n) = tcInt r f := by
  have h1 : FH.pairJ (FH.dyad j₀ R) f (j₀ + n) = ∑ P : Dy (j₀ + n), R (anc j₀ (tl P)) * 4 ^ j₀ * tint f P := by
    rw [pair_eq, pairJ_eq]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : toF (FH.dyad j₀ R) (j₀ + n) P = R (anc j₀ (tl P)) / 4 ^ n := by
      change FH.dyad j₀ R (tl P) = _
      unfold FH.dyad; rw [if_pos (show j₀ ≤ (tl P).j from Nat.le_add_right _ _)]
      have e : (tl P).j - j₀ = n := by change j₀ + n - j₀ = n; omega
      unfold anc; rw [e]
    rw [this]; unfold tme; rw [pow_add]; field_simp
  rw [h1]
  induction n with
  | zero =>
    unfold tcInt
    refine Finset.sum_congr rfl fun P _ => ?_
    have : anc j₀ (tl P) = tl P := by unfold anc tl; simp
    rw [this, hR]; field_simp
  | succ n ih =>
    rw [← ih (by rw [pair_eq, pairJ_eq]; refine Finset.sum_congr rfl fun P _ => ?_
                 have : toF (FH.dyad j₀ R) (j₀ + n) P = R (anc j₀ (tl P)) / 4 ^ n := by
                   change FH.dyad j₀ R (tl P) = _
                   unfold FH.dyad; rw [if_pos (show j₀ ≤ (tl P).j from Nat.le_add_right _ _)]
                   have e : (tl P).j - j₀ = n := by change j₀ + n - j₀ = n; omega
                   unfold anc; rw [e]
                 rw [this]; unfold tme; rw [pow_add]; field_simp)]
    symm
    calc _ = ∑ P : Dy (j₀ + n), ∑ P' : Dy (j₀ + n + 1), if par P' = P then R (anc j₀ (tl P')) * 4 ^ j₀ * tint f P' else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [tint_children hf, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P' _ => ?_
          split_ifs with h
          · rw [anc_par (Nat.le_add_right _ _), h]
          · rw [mul_zero]
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P' _ => ?_
          rw [Finset.sum_ite_eq]; simp
theorem tint_one {j : ℕ} (P : Dy j) : tint one P = (4 ^ j)⁻¹ := by
  unfold tint one; rw [setIntegral_const, vol_real]; simp
/-- `𝒞_λ` of Part E is at most Part D's -/
theorem Cl_le_Clam {q : V → ℝ} {l : FH.Tile → ℝ} {ℓ : (V → ℝ) → ℝ} (hr : Rep (toF l) ℓ) (h1 : ℓ one = FH.tot l) {σ : ℝ} (hσ : σ = if 0 ≤ FH.tot l then 1 else -1) (lm : ℝ≥0∞) :
    Cl q ℓ σ lm ≤ FH.Clam q l lm := by
  unfold FH.Clam
  refine le_iInf fun J => le_iInf fun νp => le_iInf fun νm => le_iInf fun h => ?_
  obtain ⟨⟨hJ, fp, fm, hp, hm, hf⟩, hs⟩ := h
  obtain ⟨ν, hi, htv, hn, hpz⟩ := jordan νp νm hp hm
  have hF : Feas ℓ J ν := ⟨(L2_eq J).1 hJ, fun f hf' => by
    have h2 := hf f hf'
    rw [show FH.pairJ l f = fun j => pairJ (toF l) j f from funext fun j => pair_eq l f j, work_eq] at h2
    rw [hi f hf'.continuous, ← tendsto_nhds_unique h2 (hr f hf')]; ring⟩
  rw [costI_eq]
  by_cases hl : lm = ⊤
  · subst hl
    rw [Cl_top, if_pos rfl, add_zero]
    obtain ⟨a1, a2, a3⟩ := hs rfl
    refine iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le ⟨hF, ?_⟩ le_rfl))
    rcases lt_trichotomy (FH.tot l) 0 with h | h | h
    · rw [if_neg (not_le.2 h)] at hσ
      exact ⟨fun h' => by rw [hσ] at h'; norm_num at h', fun _ => hpz (a2 h)⟩
    · rw [if_pos h.ge] at hσ
      refine ⟨fun _ => ?_, fun h' => by rw [hσ] at h'; norm_num at h'⟩
      rcases a3 h with h' | h'
      · have this0 := hF.mass; rw [hpz h', h1, h] at this0
        have := ν.fn
        have h3 : (ν.n Set.univ).toReal = 0 := by simpa using this0
        exact Measure.measure_univ_eq_zero.1 ((ENNReal.toReal_eq_zero_iff _).1 h3 |>.resolve_right (measure_ne_top _ _))
      · exact hn h'
    · rw [if_pos h.le] at hσ
      exact ⟨fun _ => hn (a1 h), fun h' => by rw [hσ] at h'; norm_num at h'⟩
  · rw [Cl_fin _ _ _ hl, if_neg hl]
    refine iInf_le_of_le J (iInf_le_of_le ν (iInf_le_of_le hF ?_))
    unfold er; rw [h1]; gcongr
open Classical in
/-- **D's E.15(7)** from the Part E statements -/
theorem D_E_15_7 (h13 : E13fun) (h157 : E_15_7) : FH.E_15_7 := by
  intro q hq l hl lm hlm C hC
  obtain ⟨qc, cq, Cq, hcq, hqb⟩ := hq
  have hE1 : E1 q cq Cq := ⟨hcq, qc, fun z => (hqb z).1, fun z => (hqb z).2⟩
  obtain ⟨hadd, α, A, hα, hα1, h14⟩ := hl
  obtain ⟨Cα, _, h13⟩ := h13 α hα hα1
  obtain ⟨ℓ, hH, hrep, _, hone⟩ := h13 A (toF l) (add_eq hadd) (E14_eq h14)
  rw [← tot_eq] at hone
  set σ : ℝ := if 0 ≤ FH.tot l then 1 else -1 with hσ
  have hsg : SgnOk σ (ℓ one) := by
    rw [hone, hσ]; split_ifs with h
    · exact ⟨Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨Or.inr rfl, by rw [abs_of_neg (not_le.1 h)]; ring⟩
  have hlt := (Cl_le_Clam (q := q) hrep hone hσ lm).trans_lt hC
  have hfin : Cl q ℓ σ lm ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hlt' : (Cl q ℓ σ lm).toReal < C := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hlt
  obtain ⟨J, j, r, ⟨hJ, hf⟩, hr1, hsgn, hcost⟩ := (h157 q cq Cq ℓ _ σ ⟨hE1, hH, hsg⟩ ((C - (Cl q ℓ σ lm).toReal) / 2) (by linarith)).1 lm hlm.ne'
  let R : FH.Tile → ℝ := fun T => if h : ∃ P : Dy j, tl P = T then r h.choose / 4 ^ j else 0
  have hR : ∀ P : Dy j, R (tl P) = r P / 4 ^ j := fun P => by
    have h : ∃ P' : Dy j, tl P' = tl P := ⟨P, rfl⟩
    simp only [R]; rw [dif_pos h, tl_inj h.choose_spec]
  have hsum : ∑ A ∈ FH.tilesAt j, R A = FH.tot l := by
    rw [sum_ta, ← hone, ← hr1]; unfold tcInt
    exact Finset.sum_congr rfl fun P _ => by rw [hR, tint_one]; rfl
  have habs : ∑ A ∈ FH.tilesAt j, |R A| = tcL1 r := by
    rw [sum_ta]; unfold tcL1
    exact Finset.sum_congr rfl fun P _ => by rw [hR, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 ^ j)]
  refine ⟨J, j, R, (L2_eq J).2 hJ, fun f hf' => ?_, hsum, fun hl => ?_, ?_⟩
  · have h1 : Tendsto (fun n => pairJ (toF l) n f - tcInt r f) atTop (𝓝 (FH.workOf J f)) := by
      rw [work_eq, show ip Q J (grad f) = ℓ f - tcInt r f by rw [← hf f hf']; ring]
      exact (hrep f hf').sub_const _
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← pair_dyad hf'.continuous r R hR k, ← pair_eq]
    unfold FH.pairJ; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  · have hs := hsgn hl
    have h4 : (0:ℝ) < 4 ^ j := by positivity
    rw [hσ] at hs
    split_ifs at hs with h
    · refine Or.inl ⟨h, fun A hA => ?_⟩
      obtain ⟨rfl, a1, a2⟩ := mem_ta.1 hA
      rw [← tl_ut A ⟨a1, a2⟩, hR]; have := hs (ut A ⟨a1, a2⟩); rw [one_mul] at this; positivity
    · refine Or.inr ⟨(not_le.1 h).le, fun A hA => ?_⟩
      obtain ⟨rfl, a1, a2⟩ := mem_ta.1 hA
      rw [← tl_ut A ⟨a1, a2⟩, hR]; have := hs (ut A ⟨a1, a2⟩)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) h4.le
  · rw [costI_eq, habs, ← hone]
    refine lt_of_le_of_lt hcost ?_
    have h0 : 0 ≤ (Cl q ℓ σ lm).toReal := ENNReal.toReal_nonneg
    generalize hx : (Cl q ℓ σ lm).toReal = x at hlt' h0 ⊢
    rw [← ENNReal.ofReal_toReal hfin, hx, er, ← ENNReal.ofReal_add h0 (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
#print axioms D_E_15_5
#print axioms D_E_15_7
end FHE
