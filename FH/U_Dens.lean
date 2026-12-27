/-
FH.U_Dens: the density of Lemma G.18 with (E1), `c_per|z|² ≤ q(z) ≤ C₃|z|²`, i.e. Lemma D.16(i) for the density used by Parts D, E, F and G. PROVED from
the inputs of G.18, once Lemma F.4 is stated with the order of constants of 0.8 item 3: `C₃` (l. 3539, (F7): it is read off `C₁, C_bare`) before the exponents.
No axioms, no `sorry`.
-/
import FH.U_G18b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable {rk : FHG.RankRule} {M : FHG.Model}
set_option linter.unusedSectionVars false
variable [Item3]
/-- Lemma F.4 for one box, unmarked, pins at rate `≤ e^{-R^{κ₁}}`, at one `F`, with the constant `C₃` shown -/
def F4uAt (rk : RankRule) (M : Model) (F : Fix3) (C3 : ℝ) : Prop := ∀ s₀ : ℝ, ∃ t : Thr, ∃ C4 > 0, ∃ R0, ∀ q : Par, ∀ μ m (R w1 z0 : ℝ)
  (b : Fin 3 → ℝ) (B : Box) (lam : Record), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ Real.exp (-(R ^ F.X.κ₁)) →
  1 ≤ w1 → w1 ≤ B.L1 → w1 ≤ B.L2 → w1 ≤ B.len → (B.L1 : ℝ) ≤ R → (B.L2 : ℝ) ≤ R → B.len ≤ R → Unrestr B lam →
  upper (Zu M F q μ m R z0 b .open_ B lam fun _ => 1) ((prm M F q μ m).p * B.vol + C3 * sq3 b * B.vol + C4 * (B.vol * w1 ^ (-1 + F.σ)))
/-- NAMED. `F4u` with `C₃ = C₃(C₁)` chosen before the exponents -/
def F4uC (rk : RankRule) (M : Model) : Prop := ∀ C1 : ℝ, ∃ C3 > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → F.X.C₁ = C1 → F4uAt rk M F C3
theorem F4uC.f4u (h : F4uC rk M) : F4u rk M := by
  intro F hF hτ s₀
  obtain ⟨C3, h3, h⟩ := h F.X.C₁
  obtain ⟨t, C4, h4, R0, h⟩ := h F hF hτ rfl s₀
  exact ⟨t, C3, h3, C4, h4, R0, h⟩
set_option maxHeartbeats 1000000 in
/-- **Lemma G.18 with (E1)**: the lower constant of `q` is `c_per` of G.14, the upper one is `C₃` of Lemma F.4 -/
theorem G18_C (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) {F : Fix3} {C3 : ℝ} (hC3 : 0 < C3) (f4 : F4uAt rk M F C3) (cutT : CutT rk M) (cut : CutN M) (cv : CvxT M)
    (hz : HolZ M) (c11 : C11D rk M) (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) : ∃ t : Thr, ∀ t' : Thr, ∀ c, SeqG rk M F (t.sup t') h e2s s₀ c →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
        (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ (∀ z, qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  obtain ⟨t1, lo⟩ := low18 hF hM hτ hcp hCp g28 cutT cv c11 s₀
  obtain ⟨t2, C4, hC4, R0, f4⟩ := f4 s₀
  obtain ⟨t3, Cc, hCc, cut⟩ := cut F hF hτ
  obtain ⟨t4, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨t1.sup (t2.sup (t3.sup t4)), fun t' c hc => ?_⟩
  have mv : ∀ {t0 : Thr}, (∀ {q D}, SPrAll rk M F q ((t1.sup (t2.sup (t3.sup t4))).sup t') s₀ D → SPrAll rk M F q t0 s₀ D) → SeqG rk M F t0 h e2s s₀ c :=
    fun hh => ⟨hc.top, fun n => hh (hc.pri n), hc.slope, hc.h14⟩
  have low := lo (t2.sup (t3.sup t4)) c (mv fun h => h.left)
  have c2 : SeqG rk M F t2 h e2s s₀ c := mv fun h => h.left.right.left
  have c3 : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ c := mv fun h => h.left.right
  have up := fun j z et (he : (0 : ℝ) < et) => up18 hF hC4 f4 c2 j z he
  -- limits at rational points
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq (fun n => fun i : ℕ × (Fin 3 → ℚ) => rat M F (c n) i.1 fun k => (i.2 k : ℝ))
  have hL' : ∀ j (r : Fin 3 → ℚ), Tendsto (fun n => rat M F (c (φ n)) j fun k => (r k : ℝ)) atTop (𝓝 (L (j, r))) := fun j r => (tendsto_pi_nhds.1 hL) (j, r)
  have ht := hφ.tendsto_atTop
  have lowφ := fun j hj z et he => ht.eventually (low j hj z et he)
  have upφ := fun j z et he => ht.eventually (up j z et he)
  have fin : ∀ {x : EReal} {u v : ℝ}, (u : EReal) ≤ x → x ≤ (v : EReal) → ((x.toReal : ℝ) : EReal) = x := fun h1 h2 =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1)
  have cn := sq3_nn
  have real : ∀ j ≥ 1, ∀ z, ∀ᶠ n in atTop, (((rat M F (c (φ n)) j z).toReal : ℝ) : EReal) = rat M F (c (φ n)) j z ∧ -1 ≤ (rat M F (c (φ n)) j z).toReal ∧
      (rat M F (c (φ n)) j z).toReal ≤ C3 * sq3 z + 1 := fun j hj z => by
    filter_upwards [lowφ j hj z 1 one_pos, upφ j z 1 one_pos] with n h1 h2
    have e := fin h1 h2
    refine ⟨e, ?_, ?_⟩
    · rw [← e, EReal.coe_le_coe_iff] at h1; have := mul_nonneg hcp.le (cn z); linarith
    · rw [← e, EReal.coe_le_coe_iff] at h2; exact h2
  have ex : ∀ j ≥ 1, ∀ z, ∃ l : ℝ, Tendsto (fun n => (rat M F (c (φ n)) j z).toReal) atTop (𝓝 l) := fun j hj => by
    refine dens hC3.le (fun x y α β ha hb hab et he => ?_) (fun z => (real j hj z).mono fun n h => h.2.2) (fun z => (real j hj z).mono fun n h => h.2.1) fun r => ?_
    · filter_upwards [real j hj x, real j hj y, real j hj (fun i => α * x i + β * y i), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0))] with n h1 h2 h3 h4 h5
      have := cvx18 hz h5 h4 x y ha hb hab h1.1.ge h2.1.ge
      rw [← h3.1, EReal.coe_le_coe_iff] at this
      linarith
    · refine ⟨(L (j, r)).toReal, ?_⟩
      have a1 := ge_of_tendsto (hL' j r) (lowφ j hj _ 1 one_pos)
      have a2 := le_of_tendsto (hL' j r) (upφ j _ 1 one_pos)
      exact (EReal.tendsto_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) a2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) a1)).comp (hL' j r)
  choose! qj hq using ex
  have hQ : ∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c (φ n)) j z) atTop (𝓝 ((qj j z : ℝ) : EReal)) := fun j hj z =>
    ((continuous_coe_real_ereal.tendsto _).comp (hq j hj z)).congr' ((real j hj z).mono fun n h => h.1)
  have b1 : ∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := ge_of_tendsto (hQ j hj z) (lowφ j hj z et he)
    rw [EReal.coe_le_coe_iff] at this; linarith
  have b2 : ∀ j ≥ 1, ∀ z, qj j z ≤ C3 * sq3 z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := le_of_tendsto (hQ j hj z) (upφ j z et he)
    rwa [EReal.coe_le_coe_iff] at this
  have b0 : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z := fun j hj z => (mul_nonneg hcp.le (cn z)).trans (b1 j hj z)
  have cφ : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ (c ∘ φ) := ⟨hc.top.comp ht, fun n => c3.pri _, fun n => hc.slope _, fun f h0 h1 => ht.eventually (hc.h14 f h0 h1)⟩
  have b3 : ∀ j ≥ 1, ∀ z, qj j z ≤ qj (j + 1) z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := mono18 (C3 := C3) (C4 := C4) (R0 := R0) (Cc := Cc) (dc := dc) hF hC3 hC4 hCc (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left) (fun q hq => cut q hq.right.left)
      (fun q D hD hS => c11 q D hD hS.right.right) cφ j z (b0 (j + 1) (by omega) z) (hQ (j + 1) (by omega) z) he
    have := le_of_tendsto (hQ j hj z) this
    rwa [EReal.coe_le_coe_iff] at this
  have b4 : ∀ j ≥ 1, Cvx (qj j) := fun j hj => by
    refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha
    · have : β = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb
    · have : α = 1 := by linarith
      subst this; simp
    refine le_of_tendsto_of_tendsto (hq j hj _) (((hq j hj x).const_mul α).add ((hq j hj y).const_mul β)) ?_
    filter_upwards [real j hj x, real j hj y, real j hj (α • x + β • y), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0))] with n h1 h2 h3 h4 h5
    have := cvx18 hz h5 h4 x y ha hb hab h1.1.ge h2.1.ge
    rwa [show (fun i => α * x i + β * y i) = α • x + β • y from rfl, ← h3.1, EReal.coe_le_coe_iff] at this
  obtain ⟨qq, h1, h2, h3, h4⟩ := q_of_qj (C3 := C3) (fun j hj z => ⟨b0 j hj z, b2 j hj z, b3 j hj z⟩) b4
  exact ⟨φ, hφ, qj, qq, ⟨hQ, h1⟩, fun j hj z => ⟨b1 j hj z, b2 j hj z, b3 j hj z⟩, b4, h2, fun z => (h3 z).2, h4⟩

/-- a density with (E1) exists on a subsequence; constants fixed after `C₁` and before the exponents -/
def DensG (rk : RankRule) (M : Model) (h : HC) (e2s C1 cq Cq : ℝ) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → F.X.C₁ = C1 → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ c, SeqG rk M F t h e2s s₀ c → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ 0 < cq ∧
    (∀ x y : Fin 3 → ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → qq (fun i => s * x i + (1 - s) * y i) ≤ s * qq x + (1 - s) * qq y) ∧ ∀ z, cq * sq3 z ≤ qq z ∧ qq z ≤ Cq * sq3 z
theorem dens_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4uC rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) (C1 : ℝ) : ∃ Cq, DensG rk M h e2s C1 cper Cq := by
  obtain ⟨C3, h3, f4⟩ := f4 C1
  refine ⟨C3, fun F hF hτ h1 s₀ => ?_⟩
  obtain ⟨t, H⟩ := G18_C hM hcp hCp g28 h3 (f4 F hF hτ h1) cutT cut cv hz c11 hF hτ s₀
  refine ⟨t.sup t, fun c hc => ?_⟩
  obtain ⟨φ, hφ, qj, qq, a1, a2, a3, a4, a5, a6⟩ := H t c hc
  refine ⟨φ, hφ, qj, qq, a1, hcp, fun x y s h0 h1 => ?_, fun z => ⟨((a2 1 le_rfl z).1).trans (a6 1 le_rfl z), a5 z⟩⟩
  have := a4.2 (Set.mem_univ x) (Set.mem_univ y) h0 (by linarith : (0 : ℝ) ≤ 1 - s) (by ring)
  simpa [Pi.add_def, Pi.smul_def] using this
end FHGR.U
#print axioms FHGR.U.dens_full
