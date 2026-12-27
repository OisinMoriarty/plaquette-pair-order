/-
FH.Q_OpA: **Operation A, one step (`FH.X.Core_split8R`), proved in the corrected form `Core_split8Q`** (the working text.md, Lemmas D.6-D.8).
Deviations from `FH.X.Core_split8R`: (1) hypothesis on the palette: it fits in the elementary intervals (`Pal.Fits P₀.B`) and has at least `2(𝖡²+16)` slots; (2) the potential vanishes on the empty set and on sets that are not
connected (`Supp`; clauses of B.D5 that `PotOk` omits). Everything else is unchanged; the constant is `C₅ = 24`. No axioms, no `sorry`.
-/
import FH.Q_Num
import FH.X_OpA
import FH.U_B8
import FH.F_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
theorem low_of {x : ℝ} {Z : ℝ≥0∞} (h : er (Real.exp x) ≤ Z) : lower x Z := by
  unfold lower; rw [← FH.U.logZ_exp]; exact FH.logZ_mono h
/-- an order of a finite set by real numbers -/
theorem ord {K : Type} [Fintype K] (g : K → ℝ) (hg : ∀ x y, x ≠ y → g x ≠ g y) : ∃ e : Fin (Fintype.card K) ≃ K, StrictMono fun i => g (e i) := by
  classical
  have inj : Function.Injective g := fun x y h => by by_contra hc; exact hg x y hc h
  letI : LinearOrder K := LinearOrder.lift' g inj
  let e := Fintype.orderIsoFinOfCardEq K rfl
  exact ⟨e.toEquiv, fun i j hij => (e.strictMono hij : e i < e j)⟩
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ}
/-- the choice of the crossing times: windows of length `δ`, `δ`-separated from each other and from the inherited times -/
theorem times {D : PD} (hD : D.J = J) {r : ℝ} (h : Wr P Q J r) (hfit : Pal.Fits P.B) (hsl : ∀ κ, slot D κ < Pal.N) {δ : ℝ} (hδ : 0 < δ) (hn : 4 * δ * ((lam.acts.length : ℝ) + Fintype.card D.K + 1) ≤ Pal.len) :
    ∃ (eq : Fin (Fintype.card D.K) ≃ D.K) (a : Fin (Fintype.card D.K) → ℝ), ∀ t ∈ Set.univ.pi fun i => Set.Icc (a i) (a i + δ),
      StrictMono t ∧ Tim D Pal Q (fun κ => t (eq.symm κ)) ∧ ∀ κ, ∀ b ∈ lam.acts, δ ≤ |t (eq.symm κ) - b.t| := by
  classical
  subst hD
  let A : Finset ℝ := (lam.acts.map fun b => b.t).toFinset
  have hA : (A.card : ℝ) ≤ lam.acts.length := by
    have := List.toFinset_card_le (lam.acts.map fun b => b.t); rw [List.length_map] at this; exact_mod_cast this
  obtain ⟨g, g1, g2, g3⟩ := slots (fun κ => base D Q κ + Pal.lo (slot D κ)) Pal.hlen A hδ (le_trans (by gcongr) hn)
  obtain ⟨eq, heq⟩ := ord g fun x y hxy he => by have := g3 x y hxy; rw [he, sub_self, abs_zero] at this; linarith
  refine ⟨eq, fun i => g (eq i), fun t ht => ?_⟩
  have ht' : ∀ i, g (eq i) ≤ t i ∧ t i ≤ g (eq i) + δ := fun i => ht i (Set.mem_univ _)
  have hk : ∀ κ, g κ ≤ t (eq.symm κ) ∧ t (eq.symm κ) ≤ g κ + δ := fun κ => by have := ht' (eq.symm κ); rwa [Equiv.apply_symm_apply] at this
  refine ⟨fun i j hij => ?_, ⟨hsl, ?_, fun κ => (g1 κ).1.trans (hk κ).1, fun κ => (hk κ).2.trans (g1 κ).2⟩, fun κ b hb => ?_⟩
  · have a := heq hij; simp only at a
    have b := g3 (eq i) (eq j) fun he => hij.ne (eq.injective he)
    rw [abs_sub_comm, abs_of_pos (by linarith)] at b
    linarith [(ht' i).2, (ht' j).1]
  · refine le_trans hfit ?_
    have := h.len; have := h.lo; have := h.B8; linarith
  · have a := g2 κ b.t (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩))
    obtain ⟨k1, k2⟩ := hk κ
    rcases le_abs.1 a with a | a
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
/-- **the corrected statement** -/
def Core_split8Q (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := Pal.Fits P₀.B → 2 * (P₀.B ^ 2 + 16) ≤ Pal.N → ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k, KOk P₀ c k → ∀ Cm : ℝ, 0 ≤ Cm →
  ∃ Cm' Eg w₀ : ℝ, 0 ≤ Cm' ∧ 0 ≤ Eg ∧ ∀ (S : State), MOk P₀ (c.kk k) S → Supp S.Φ → ∀ (Q : Box) (lam : Record) (a : ℝ) (ext : Ext),
  Near (c.kk k) Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam → InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ P₀.h₀ / 4 →
  ∃ (m : ℕ) (Sl : Set (Fin m → ℝ)) (W : Fin 8 → Box) (rW : Fin 8 → (Fin m → ℝ) → Record) (I : Fin 8 → Finset Face)
    (u : Fin 8 → Face → ℝ) (emb : Fin 8 → Tile → Tile), Sl.Nonempty ∧ ∑ i, (W i).vol = Q.vol ∧
    (∀ i, Near (c.kk k) (W i) ∧ (W i).s = Q.s / 2 ∧ (I i).Nonempty ∧
      (¬ (.x1lo ∈ I i ∧ .x1hi ∈ I i) ∧ ¬ (.x2lo ∈ I i ∧ .x2hi ∈ I i) ∧ ¬ (.tlo ∈ I i ∧ .thi ∈ I i)) ∧
      (∀ f ∉ I i, |u i f| ≤ C₅ * a + Cm' * (1 + Real.log Q.s) / Q.s) ∧
      ∀ t ∈ Sl, WellFormed (W i) (rW i t) ∧ netCount (W i) (rW i t) = 0 ∧ netParity (W i) (rW i t) = 0 ∧
        (∀ f ∉ I i, RegFace Pal S.P (W i) (rW i t) f (u i f)) ∧ RawEmb S.P.B Q lam (W i) (rW i t) (I i) (emb i) ∧
        (∀ b ∈ (rW i t).acts, ∀ j ≤ 2 ^ lastLevel S.P.B (W i).s,
          (W i).s ^ (-Cm') ≤ |b.t - tplane (W i) (lastLevel S.P.B (W i).s) j|) ∧
        ((rW i t).acts.Pairwise fun b b' => b.u.x = b'.u.x → (W i).s ^ (-Cm') ≤ |b.t - b'.t|) ∧ (∀ b ∈ (rW i t).acts, b.kind = .half) ∧ FH.X.SiteGap Pal (rW i t) (I i)) ∧
    ∀ x : Fin 8 → ℝ, (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (∑ i, x i - Eg * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam)
theorem ampz (P : Params) (y : Ev) (h : y.2.isPin = false) : ampL P 0 z3 y = P.τ / 2 := by
  obtain ⟨t, e⟩ := y
  cases e
  · simp [ampL, amplitude, mvE, z3]
  · simp [FreeEvent.isPin] at h
/-- the integers and the palette data of one step, without times -/
theorem pre {Cm a : ℝ} (hd : D1 P c) (hN : Near c Q) (hs : 2 * (P.B : ℝ) ≤ Q.s) (hs4 : 4 ≤ Q.s) (hI : InhPorts P Cm a Q lam) (hCm : 0 ≤ Cm) (ha : 0 ≤ a) (ha' : a ≤ P.h₀ / 4)
    (hw : (2 * (4 + 144 * Cm) / (1 / (4 * (P.B : ℝ) ^ 2))) ^ 2 ≤ Q.s) :
    ∃ f N M u Y, Dat P Q lam (lastLevel P.B (Q.s / 2)) f N M u Y ∧ (∀ e, |u e| ≤ 24 * a + (4 + 144 * Cm) * (1 + Real.log Q.s) / Q.s) ∧ Usm P u ∧ Rok Q lam ∧ (lam.acts.length : ℝ) ≤ 16 * (1 + 2 * Cm) * Q.s ^ 2 := by
  have b8 := B8 hd
  have hB : 0 < P.B := by have : (0:ℝ) < P.B := by linarith
                          exact_mod_cast this
  have hb := big_of hd (by linarith) (by linarith) hN
  have s0 : 0 < Q.s := by linarith
  have l0 : 0 ≤ Real.log Q.s := Real.log_nonneg (by linarith)
  have hl := last_half hB hs
  have hR : Rok Q lam := ⟨hI.wf, hI.half, fun b hb' he => by
    have := hI.plane b hb' (2 ^ lastLevel P.B (Q.s / 2) * 1) (by rw [hl, pow_succ]; omega)
    rw [hl, pt_J, he, sub_self, abs_zero] at this
    exact absurd this (not_le.2 (Real.rpow_pos_of_pos s0 _))⟩
  have mem : ∀ (v : V8) g, emb v ⟨g, 0, 0, 0⟩ ∈ allTiles P.B Q := fun v g => emb_mem hB hs v (by
    unfold allTiles; exact Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), mem_tilesAt_D.2 ⟨rfl, by norm_num, by norm_num⟩⟩)
  have wd : ∀ (v : V8) g, (emb v ⟨g, 0, 0, 0⟩).width Q = Q.s / 2 := fun v g => by
    rw [emb_width]; unfold Tile.width; rw [ch_s]; simp
  have lg : Real.log (2 + Q.s / 2) ≤ Real.log Q.s := Real.log_le_log (by linarith) (by linarith)
  have lg0 : 0 ≤ Real.log (2 + Q.s / 2) := Real.log_nonneg (by linarith)
  set Y := a * (Q.s / 2) ^ 2 + Cm * (1 + Q.s / 2 * Real.log Q.s) with hY
  obtain ⟨f, N, M, u, D⟩ := data (P := P) hb hR s0 hI.net (Y := Y) (fun v g _ => by
    have := hI.fl _ (mem v g); rw [wd] at this
    refine this.trans ?_; rw [hY]; gcongr) (lastLevel P.B (Q.s / 2))
  have hu : ∀ e, |u e| ≤ 24 * a + (4 + 144 * Cm) * (1 + Real.log Q.s) / Q.s := fun e => by
    refine (D.u e).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have e1 : (24 * a + (4 + 144 * Cm) * (1 + Real.log Q.s) / Q.s) * (Q.s / 2) ^ 2 = 24 * a * (Q.s / 2) ^ 2 + (1 + 36 * Cm) * (1 + Real.log Q.s) * Q.s := by field_simp; ring
    rw [e1, hY]
    have q1 : 0 ≤ Cm * (Q.s - 4) := mul_nonneg hCm (by linarith)
    have q2 : 0 ≤ Cm * Real.log Q.s * Q.s := by positivity
    have q3 : 0 ≤ Real.log Q.s * Q.s := by positivity
    nlinarith
  refine ⟨f, N, M, u, Y, D, hu, fun e => (hu e).trans ?_, hR, ?_⟩
  · have h1 := small_log (C := 4 + 144 * Cm) (X := 1 / (4 * (P.B : ℝ) ^ 2)) (by positivity) (by positivity) s0 hw
    have := hd.h0le
    linarith
  · have X := acts_len hb hR (X := (1 + 2 * Cm) * Q.s ^ 2) fun v g hg hgl => by
      have := hI.cnt _ (mem v g) (by rw [emb_f]; exact hgl)
      rw [wd] at this
      refine this.trans ?_
      have h1 := hd.h0le
      have l2 : Real.log (2 + Q.s / 2) ≤ Q.s := by have := Real.log_le_sub_one_of_pos (show 0 < 2 + Q.s / 2 by linarith); linarith
      have : a + 6 * ((P.B : ℝ) ^ 2)⁻¹ ≤ 1 := by have := hd.six; linarith
      calc (a + 6 * ((P.B : ℝ) ^ 2)⁻¹) * (Q.s / 2) ^ 2 + Cm * (1 + Q.s / 2 * Real.log (2 + Q.s / 2)) ≤ 1 * (Q.s / 2) ^ 2 + Cm * (1 + Q.s / 2 * Q.s) := by gcongr
        _ ≤ _ := by have : Cm * 1 ≤ Cm * Q.s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hCm
                    nlinarith [sq_nonneg Q.s]
    linarith
set_option maxHeartbeats 1000000 in
/-- **Operation A, one step, is true with a palette of sufficient capacity** -/
theorem core_split8Q (P₀ : Params) (c : DConst) (Pal : Palette) : Core_split8Q P₀ c Pal := by
  intro hfit hnum
  refine ⟨24, by norm_num, fun k hk Cm hCm => ?_⟩
  set b2 : ℝ := (P₀.B : ℝ) ^ 2 with hb2
  have b20 : 0 ≤ b2 := sq_nonneg _
  set Cu := 4 + 144 * Cm with hCu
  set C0 := 16 * (1 + 2 * Cm) + 8 * (b2 + 8) + 1 with hC0
  set Tl := |Real.log (P₀.τ / 2)| with hTl
  have hC00 : 0 < C0 := by positivity
  set Cp := Cu + 8 + 2 * Cm with hCp
  refine ⟨Cp, 288 + C0 * (Tl + 4), max (max (max (2 * (P₀.B : ℝ)) 4) ((2 * Cu / (1 / (4 * b2))) ^ 2)) (max (4 * C0 / Pal.len) (1 / Pal.gap)), by positivity, by positivity, ?_⟩
  intro S hS hE Q lam a ext hN hBs hw he hI ha ha'
  have hB : S.P.B = P₀.B := hS.same.B
  have hd := hS.d1
  have w1 := (le_max_left _ _).trans hw; have w2 := (le_max_right _ _).trans hw
  have w3 := (le_max_left _ _).trans w1; have w4 := (le_max_right _ _).trans w1
  have hs : 2 * (S.P.B : ℝ) ≤ Q.s := by rw [hB]; exact (le_max_left _ _).trans w3
  have hs4 : 4 ≤ Q.s := (le_max_right _ _).trans w3
  have w5 := (le_max_left _ _).trans w2; have w6 := (le_max_right _ _).trans w2
  clear hw w1 w2 w3
  have s0 : 0 < Q.s := by linarith
  have s1 : 1 ≤ Q.s := by linarith
  have l0 : 0 ≤ Real.log Q.s := Real.log_nonneg s1
  obtain ⟨f, N, M, u, Y, D, hu, us, hR, hlen⟩ := pre hd hN hs hs4 hI hCm ha (by rw [hS.same.h₀]; exact ha') (by rw [hB]; exact w4)
  set J := lastLevel S.P.B (Q.s / 2) with hJ
  have hr := wr_of hd hs hN hJ
  have hb := big_of hd (by linarith [B8 hd]) (by linarith [B8 hd]) hN
  have hBp : 0 < S.P.B := by have := B8 hd; have : (0:ℝ) < S.P.B := by linarith
                             exact_mod_cast this
  obtain ⟨b, hbp⟩ := par8 (demp Q lam) (demp_zero hb hR hI.par)
  have cK := cardK hr D us b
  rw [hB] at cK
  set δ : ℝ := (Q.s ^ 4)⁻¹ with hδ
  have δ0 : 0 < δ := by positivity
  have tot : (lam.acts.length : ℝ) + Fintype.card (mkD J N b).K + 1 ≤ C0 * Q.s ^ 2 := by
    have : 1 ≤ Q.s ^ 2 := by nlinarith
    rw [hC0]; nlinarith
  have hn : 4 * δ * ((lam.acts.length : ℝ) + Fintype.card (mkD J N b).K + 1) ≤ Pal.len := by
    have hp := Pal.hlen
    calc _ ≤ 4 * δ * (C0 * Q.s ^ 2) := by gcongr
      _ = 4 * C0 / Q.s ^ 2 := by rw [hδ]; field_simp
      _ ≤ 4 * C0 / Q.s := by apply div_le_div_of_nonneg_left (by positivity) s0; nlinarith
      _ ≤ Pal.len := by rw [div_le_iff₀ s0]; rw [div_le_iff₀ hp] at w5; linarith
  obtain ⟨eq, α, ht⟩ := times (Pal := Pal) (lam := lam) (D := mkD J N b) rfl hr (by rw [hB]; exact hfit) (slot_of hr D us b (by rw [hB]; exact hnum)) δ0 hn
  set Sl : Set (Fin (Fintype.card (mkD J N b).K) → ℝ) := Set.univ.pi fun i => Set.Icc (α i) (α i + δ) with hSl
  have hcnt := cnt_of hd hr hb D us
  let e1 : Fin (Fintype.card (mkD J N b).K) → FreeEvent := fun i => evK (mkD J N b) Q (eq i)
  have eL : ∀ t : Fin (Fintype.card (mkD J N b).K) → ℝ, lK Q (fun κ => t (eq.symm κ)) eq = lst t e1 := fun t => by
    unfold lK; congr 1; funext i; beta_reduce; rw [Equiv.symm_apply_apply]
  have st : ∀ t ∈ Sl, St Pal S.P Q lam J f N M u Y b (fun κ => t (eq.symm κ)) (lst t e1) := fun t h =>
    ⟨hb, hR, hr.wid, hBp, hs, hJ, D, hbp, (ht t h).2.1, by rw [← eL]; exact lK_isL eq, hcnt⟩
  let q8 : Fin 8 ≃ V8 := (Fintype.equivFinOfCardEq (by simp)).symm
  -- the exponent of the separation
  set ρ : ℝ := (Q.s / 2) ^ (-Cp) with hρ
  have h2 : 1 ≤ Q.s / 2 := by linarith
  have sq2 : Q.s ≤ (Q.s / 2) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have pw : ∀ y : ℝ, 0 ≤ y → 2 * y ≤ Cp → ρ ≤ Q.s ^ (-y) := fun y hy hy' => by
    rw [hρ, Real.rpow_neg (by linarith), Real.rpow_neg s0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos s0 _) ?_
    calc Q.s ^ y ≤ ((Q.s / 2) ^ (2 : ℝ)) ^ y := Real.rpow_le_rpow s0.le sq2 hy
      _ = (Q.s / 2) ^ (2 * y) := by rw [← Real.rpow_mul (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2 hy'
  have Cu0 : 0 ≤ Cu := by positivity
  have ρ1 : ρ ≤ δ := by
    have := pw 4 (by norm_num) (by rw [hCp]; linarith)
    rwa [Real.rpow_neg s0.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have ρ2 : ρ ≤ Q.s ^ (-Cm) := pw Cm hCm (by rw [hCp]; linarith)
  have ρ3 : ρ ≤ Pal.gap := by
    have := pw 1 (by norm_num) (by rw [hCp]; linarith)
    rw [Real.rpow_neg s0.le, Real.rpow_one] at this
    refine this.trans ?_
    have g := Pal.hgap
    rw [div_le_iff₀ g] at w6
    rw [inv_le_iff_one_le_mul₀ s0]; linarith
  have hKO : KOk S.P (c.kk k) (c.kk k).k₀ := by unfold KOk at hk ⊢; rw [hB]; exact hk
  refine ⟨_, Sl, fun i => ch Q (q8 i), fun i t => rq Pal Q lam J M b (lst t e1) (q8 i), fun i => IF (q8 i), fun i => uF u (q8 i), fun i => emb (q8 i),
    ⟨α, fun i _ => ⟨le_rfl, by linarith⟩⟩, ?_, fun i => ⟨near_ch hd hKO hb hN _, ch_s _, ?_, ?_, fun g _ => ?_, fun t h => ?_⟩, fun x hx => ?_⟩
  · rw [Equiv.sum_comp q8 fun v => (ch Q v).vol]; exact vol_sum hb
  · refine ⟨fx (q8 i), mem_IF.2 ?_⟩
    unfold fx; rcases f2 (q8 i).1 with h | h <;> rw [h] <;> simp [tch, h]
  · simp only [mem_IF, tch]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (h.1.symm.trans h.2) (by decide)
  · refine uF_abs (fun e => (hu e).trans ?_) _ _
    have : Cu * (1 + Real.log Q.s) / Q.s ≤ Cp * (1 + Real.log Q.s) / Q.s := by gcongr; rw [hCp]; linarith
    linarith
  · have T := st t h
    have sp := sep_all (D := mkD J N b) hb hR hr.wid (ht t h).2.1 eq (mW' Pal Q J M b) (q8 i) (ρ := ρ) ρ3 (fun b' hb' j hj => by
        have := hI.plane b' hb' j (by rw [last_half hBp hs]; exact hj)
        rw [last_half hBp hs] at this; exact ρ2.trans this)
      (hI.site.imp fun hh hx => ρ2.trans (hh hx)) (fun κ b' hb' => ρ1.trans ((ht t h).2.2 κ b' hb'))
    rw [eL] at sp
    have sg := site_gap (D := mkD J N b) hb hR hr.wid (ht t h).2.1 eq (mW' Pal Q J M b) (q8 i)
    rw [eL] at sg
    refine ⟨T.wf _, T.net _, T.even _, fun g hg => T.reg _ hg, T.raw _, ?_, ?_, T.half _, sg⟩
    · intro b' hb' j hj
      simp only at hj ⊢
      rw [ch_s] at hj ⊢
      exact sp.1 b' hb' j hj
    · simp only; rw [ch_s]; exact sp.2
  -- the kernels
  have hU : ∀ b' ∈ lam.acts, b'.u.x ∈ Q.sites ∧ Q.t0 < b'.t ∧ b'.t < Q.t1 ∧ b'.t ≠ pt Q 1 := fun b' hb' => ⟨(hI.wf b' hb').1, (hI.wf b' hb').2.1, (hI.wf b' hb').2.2.1, hR.tm b' hb'⟩
  have τ0 := S.P.hτ
  have G := glue (two hb) hS.pot hS.meas hE (wm := mW' Pal Q J M b) hU he e1 (fun i => ok_ev hb hr.wid (eq i).1.2.1.2 (List.get_mem _ (eq i).2)) (Sl := Sl) (MeasurableSet.univ_pi fun i => measurableSet_Icc)
    (fun t h => ⟨(ht t h).1, fun i => by
      have l := (ht t h).2.1.lay (eq i)
      simp only [Equiv.symm_apply_apply] at l
      have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q; have hq := Q.hlen; have T3 : Q.t1 = Q.t0 + Q.len := rfl
      refine ⟨?_, ?_, ?_, cr_ev hb hr.wid (eq i).1.2.1.2 _ l⟩ <;> rcases f2 (eq i).1.1.2.2 with h | h <;> rw [h] at l <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at l
      · linarith
      · linarith
      · linarith
      · linarith
      · exact l.2.ne
      · exact l.1.ne'⟩)
    (A := S.P.τ / 2) (by positivity) (fun i t => (ampz _ _ rfl).ge) (fun v => x (q8.symm v)) (fun t h v _ => by
      have := hx t h (q8.symm v) .open_ trivial
      simpa only [Equiv.apply_symm_apply] using this)
  have vS : volume Sl = er (δ ^ (Fintype.card (mkD J N b).K)) := by
    rw [hSl, volume_pi_pi]; simp [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_pow δ0.le]
  have sx : ∑ v, x (q8.symm v) = ∑ i, x i := Equiv.sum_comp q8.symm x
  rw [vS, sx, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at G
  refine low_of (le_trans (ENNReal.ofReal_le_ofReal ?_) G)
  have p1 : (S.P.τ / 2) ^ (Fintype.card (mkD J N b).K) = Real.exp ((Fintype.card (mkD J N b).K) * Real.log (P₀.τ / 2)) := by rw [Real.exp_nat_mul, Real.exp_log (by rw [← hS.same.τ]; positivity), hS.same.τ]
  have p2 : δ ^ (Fintype.card (mkD J N b).K) = Real.exp ((Fintype.card (mkD J N b).K) * -(4 * Real.log Q.s)) := by
    rw [Real.exp_nat_mul]; congr 1
    rw [Real.exp_neg, hδ]; congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log s0]
  rw [p1, p2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have bd := bd_sum hd hKO hb hN hs
  have ε1 := hS.pot.small; have ε0 := hS.eps
  have bn : (0 : ℝ) ≤ ((∑ v, (bdC (ch Q v)).card : ℕ) : ℝ) := Nat.cast_nonneg _
  have be : ((∑ v, (bdC (ch Q v)).card : ℕ) : ℝ) * S.P.ε₀ ≤ 144 * Q.s ^ 2 := by
    calc _ ≤ 144 * Q.s ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have mC : ((Fintype.card (mkD J N b).K) : ℝ) ≤ C0 * Q.s ^ 2 := by have : (0:ℝ) ≤ lam.acts.length := Nat.cast_nonneg _; linarith
  have tl : -Tl ≤ Real.log (P₀.τ / 2) := neg_abs_le _
  have T0 : 0 ≤ Tl := abs_nonneg _
  have m0 : (0:ℝ) ≤ (Fintype.card (mkD J N b).K) := Nat.cast_nonneg _
  have lossm : ((Fintype.card (mkD J N b).K) : ℝ) * (Tl + 4 * Real.log Q.s) ≤ C0 * Q.s ^ 2 * ((Tl + 4) * (1 + Real.log Q.s) ^ 2) := by
    refine mul_le_mul mC ?_ (by positivity) (by positivity)
    nlinarith [mul_nonneg T0 l0, mul_nonneg l0 l0, mul_nonneg T0 (mul_nonneg l0 l0)]
  have q1 : 288 * Q.s ^ 2 ≤ 288 * Q.s ^ 2 * (1 + Real.log Q.s) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have q2 : -((Fintype.card (mkD J N b).K) * Tl) ≤ (Fintype.card (mkD J N b).K) * Real.log (P₀.τ / 2) := by nlinarith
  have q3 : (288 + C0 * (Tl + 4)) * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2) = 288 * Q.s ^ 2 * (1 + Real.log Q.s) ^ 2 + C0 * Q.s ^ 2 * ((Tl + 4) * (1 + Real.log Q.s) ^ 2) := by ring
  rw [q3]
  linarith
#print axioms core_split8Q
end FH.QG
