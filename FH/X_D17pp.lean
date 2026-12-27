/-
FH.X_D17pp: Lemma D.17″ from the corrected statements. The proof is that of FH.DX_D17pp.
No axioms, no `sorry`.
-/
import FH.X_Fill
import FH.DX_D17pp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- the properties of a core record that the region around the core uses; new: its actions are half-actions (it is cut from a free history,
Lemma D.17′), so all its times are in its clock list, which has no repetition by test 3 -/
def CoreRec (P : Params) (a ω : ℝ) (v : V3_D) (Qv : Box) (k : ℕ) (hk : 5 ≤ k) (r : Record) : Prop :=
  (∀ a ∈ r.acts, a.kind = .half) ∧ netCount (coreBox Qv k hk) r = 0 ∧ netParity (coreBox Qv k hk) r = 0 ∧ GoodCore P a ω v Qv (coreBox Qv k hk) k r

/-- R3: Lemma D.17′ (`DR.D_17'v`) with the virtual cell an exact cube of side `d_j`, as in the text ("inside a box of side `d`", a translate of `Q^{(j)}`; l. 3397). `D_17'v` gave only a near-cube
with the constant `k₀`; then the outermost cubes of D.17″ could deviate by `k₀ + O(c_P)`, not by `½k₀ + 3c_P ≤ k₀` as the text computes. -/
def D_17'c (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0, ∃ c₁ > 0, ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  ∀ o : ℤ × ℤ, ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 1 ∧ ENNReal.ofReal c₁ ≤ volume Θ ∧
  ∀ θ ∈ Θ, ∃ Qv : Box, Qv.IsNearCube 0 ∧ Qv.s = dj (R.D n) j ∧ (cp : ℤ) ∣ Qv.x1 - o.1 ∧ (cp : ℤ) ∣ Qv.x2 - o.2 ∧
    (∃ i : ℤ, Qv.t0 = θ + i) ∧
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ)),
      (∀ i ∈ F, ∀ i' ∈ F, d i = d i' → i = i') ∧
      (∀ i ∈ F, (d i).Ok (coreBox Qv k hk) ∧ MeasurableSet (G i) ∧ ∀ ts ∈ G i, StrictMono ts ∧
        netCount (coreBox Qv k hk) ((d i).rcd ts) = 0 ∧ netParity (coreBox Qv k hk) ((d i).rcd ts) = 0 ∧
        GoodCore (R.S n).P (aR (R.S n).P (R.D n)) ω v Qv (coreBox Qv k hk) k ((d i).rcd ts)) ∧
      lower ((R.S n).P.p * (coreBox Qv k hk).vol -
          aR (R.S n).P (R.D n) ^ 2 * (coreBox Qv k hk).vol * (qstar q v + ω))
        (∑ i ∈ F, ∫⁻ ts in G i, ENNReal.ofReal (((R.S n).P.τ / 2) ^ (d i).n) *
          Zfree (R.S n) 0 .open_ (coreBox Qv k hk) ((d i).rcd ts))

/-- **Core_shell17**, R3: `Qv` is an exact cube (see `D_17'c`). `ξ = 2^{-k}`; `C₅` (anchors, visited sums) is fixed before `ξ`; `C_ξ` before `ω, ε'`. For the given box and its face times there is
an exceptional set `Ex` of time phases with measure below any fixed `c₁` ("outside the set of measure `o(1)`"). For every other phase and every good core
record `𝔠`: the cubes of side `ξd` in the two layers, at most `12·4^k`, anchors `≤ (C₅ + C_ξ(ω^{1/2}+ε'))a`, visited sums `≤ C₅(ω+ξ)a²d³`, each raw cell with
one raw face and a root record of side `d` with tests as in item 1. `Zr 𝔠` is the kernel of the region around the core. Second gluing: the sentence at the end
of item 3 of D.17′. No lower bound for a kernel is asserted. -/
def Core_shell17 (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop) : Prop :=
  ∀ Mv > 0, ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (k : ℕ) (hk : 5 ≤ k), ∃ Cξ : ℝ, 0 ≤ Cξ ∧ ∀ ω > 0, ω ≤ 1 → ∀ ε' > 0, ε' ≤ 1 →
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ v : V3_D, Real.sqrt (V3_D.sq v) ≤ Mv → ∀ (cp : ℕ), (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ c₁ > 0, ∀ j : ℕ, ∃ Cm Csep Eg : ℝ, 0 ≤ Cm ∧ 0 ≤ Eg ∧ ∀ᶠ n in atTop,
  let S := R.S n; let P := S.P; let a := aR P (R.D n); let d := dj (R.D n) j; let T := a ^ 2 * d ^ 3
  ∀ (Q : Box) (lam : Record) (u : Face → ℝ) (ext : Ext), Near c Q → Q.s = d → ext.ok Q lam → Regular Pal P Q lam u →
    (∀ f, |u f - a * f.dot v| ≤ ε' * a) →
  d ^ 3 ≤ 2 * Q.vol ∧ ∃ (o : ℤ × ℤ) (Ex : Set ℝ), volume Ex < ENNReal.ofReal c₁ ∧
  ∀ θ ∈ Set.Ico (0 : ℝ) 1 \ Ex, ∀ Qv : Box, Qv.IsNearCube 0 → Qv.s = d → (cp : ℤ) ∣ Qv.x1 - o.1 → (cp : ℤ) ∣ Qv.x2 - o.2 → (∃ i : ℤ, Qv.t0 = θ + i) →
  0 ≤ (coreBox Qv k hk).vol ∧ (coreBox Qv k hk).vol ≤ Q.vol ∧
  ∃ (F : Record → Fill) (Zr : Record → ℝ≥0∞),
    (∀ r, CoreRec P a ω v Qv k hk r →
      FillOk Pal P c Cm Csep P.h₀ 1 (12 * 4 ^ k) d (d / 2 ^ k) ((C₅ + Cξ * (Real.sqrt ω + ε')) * a) T (Q.vol - (coreBox Qv k hk).vol)
        (C₅ * (ω + 1 / 2 ^ k) * T) (F r) ∧
      FillGlue S (F r) (Eg * (d ^ 2 * (1 + Real.log d) ^ 2)) (Zr r)) ∧
    ∀ (Fs : Finset ℕ) (dat : ℕ → CoreDatum) (G : ∀ i, Set (Fin (dat i).n → ℝ)), (∀ i ∈ Fs, ∀ i' ∈ Fs, dat i = dat i' → i = i') →
      (∀ i ∈ Fs, (dat i).Ok (coreBox Qv k hk) ∧ MeasurableSet (G i) ∧ ∀ ts ∈ G i, StrictMono ts ∧ CoreRec P a ω v Qv k hk ((dat i).rcd ts)) →
      ∀ x y : ℝ, (∀ i ∈ Fs, ∀ ts ∈ G i, lower x (Zr ((dat i).rcd ts))) →
        lower y (∑ i ∈ Fs, ∫⁻ ts in G i, ENNReal.ofReal ((P.τ / 2) ^ (dat i).n) * Zfree S 0 .open_ (coreBox Qv k hk) ((dat i).rcd ts)) →
        lower (y + x - Eg * (d ^ 2 * (1 + Real.log d) ^ 2)) (Zfree S 0 ext Q lam)

theorem rcd_half (d : CoreDatum) (ts : Fin d.n → ℝ) : ∀ a ∈ (d.rcd ts).acts, a.kind = .half := by
  intro a ha
  simp only [CoreDatum.rcd, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha; rfl

set_option maxHeartbeats 4000000 in
/-- **Lemma D.17″ from its citations.** -/
theorem D_17''g_of_citations {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (hcP : ∃ qP, CPis c qP) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (h14 : DR.D_14g A P₀ c Pal Ok)
    (h8 : D8atc P₀ c Pal cH C₁ Cρ) (hA : DR.OpA1 P₀ c Pal) (h16 : ∃ cper > 0, ∃ C₃ Cq, D_16_ig A P₀ c Ok cper C₃ Cq)
    (h17 : D_17'c A P₀ c Ok) (hcore : Core_shell17 A P₀ c Pal Ok) :
    DR.D_17''g A P₀ c Pal Ok := by
  classical
  intro Mv hMv ε₁ hε₁
  by_cases hex : ∃ S, StateOk P₀ c S
  swap
  · exact ⟨1, one_pos, fun R => absurd ⟨_, R.ok 0⟩ hex⟩
  obtain ⟨Ch, hCh, A₀, hA₀, hfill⟩ := fill_cost hcH hex hOkM h14 h8 hA
  obtain ⟨C₅, hC₅, hcore⟩ := hcore Mv hMv
  -- choice of `ξ = 2^{-k}`
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℕ, 5 ≤ k ∧ Ch * (12 * (C₅ + 1) ^ 2 + C₅) * (1 / 2) ^ k ≤ ε₁ / 16 := by
    have : Tendsto (fun k : ℕ => Ch * (12 * (C₅ + 1) ^ 2 + C₅) * (1 / 2 : ℝ) ^ k) atTop (𝓝 (Ch * (12 * (C₅ + 1) ^ 2 + C₅) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    obtain ⟨k, h⟩ := eventually_atTop.1 (this.eventually_le_const (show 0 < ε₁ / 16 by positivity))
    exact ⟨max k 5, le_max_right _ _, h _ (le_max_left _ _)⟩
  obtain ⟨Cξ, hCξ, hcore⟩ := hcore k hk
  -- choice of `ω, ε'`
  set e₀ : ℝ := 1 / (2 * (Cξ + 1)) with he₀
  have he00 : 0 < e₀ := by positivity
  set ω : ℝ := min 1 (min (e₀ ^ 2) (min (ε₁ / 8) (ε₁ / (16 * (Ch * C₅ + 1))))) with hω
  have hω0 : 0 < ω := by positivity
  have hω1 : ω ≤ 1 := min_le_left _ _
  have hω2 : Real.sqrt ω ≤ e₀ := Real.sqrt_le_iff.2 ⟨he00.le, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hω3 : ω ≤ ε₁ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hω4 : Ch * C₅ * ω ≤ ε₁ / 16 := by
    have h := (min_le_right 1 _).trans ((min_le_right (e₀ ^ 2) _).trans (min_le_right (ε₁ / 8) (ε₁ / (16 * (Ch * C₅ + 1)))))
    rw [← hω, le_div_iff₀ (by positivity)] at h
    nlinarith
  set ε' : ℝ := min 1 e₀ with hε'
  have hε'0 : 0 < ε' := lt_min one_pos he00
  have hAn1 : Cξ * (Real.sqrt ω + ε') ≤ 1 := by
    have h1 : Real.sqrt ω + ε' ≤ 2 * e₀ := by linarith [min_le_right 1 e₀]
    calc _ ≤ Cξ * (2 * e₀) := by gcongr
      _ = Cξ / (Cξ + 1) := by rw [he₀]; field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨ε', hε'0, fun R hRO qj q hq N z v hzv => ?_⟩
  have hqs : ∀ w, 0 ≤ qstar q w := by
    obtain ⟨cper, hcper, C₃, Cq, h16⟩ := h16
    obtain ⟨_, _, h1, h2, _⟩ := h16 R hRO qj q hq
    exact fun w => qstar_nonneg ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩ w
  obtain ⟨qP, hqP, hcPq⟩ := hcP
  have hcp : ((b₀ * qP : ℕ) : ℝ) = c.cP := by rw [hcPq]; push_cast; rfl
  have h17k := fun i : Fin N => h17 R hRO qj q hq (b₀ * qP) hcp ⟨qP, rfl⟩ (z i) (v i) (hzv i).1 k hk ω hω0
  choose c₁ hc₁ j₁ h17k using h17k
  refine ⟨Finset.univ.sup j₁, fun j hj => ?_⟩
  rw [eventually_all]
  intro i
  have h17i := h17k i j ((Finset.le_sup (Finset.mem_univ i)).trans hj)
  obtain ⟨Cm, Csep, Eg, hCm, hEg, hcore⟩ := hcore ω hω0 hω1 ε' hε'0 (min_le_left _ _) R hRO (v i) (hzv i).2 (b₀ * qP) hcp ⟨qP, rfl⟩ (c₁ i) (hc₁ i) j
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  set κ : ℝ := ((2 : ℝ) ^ (j + 1)) ^ (-P₀.γ) with hκ
  have hκ0 : 0 < κ := by positivity
  set η : ℝ := ε₁ / 32 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨d₀, hd₀, hfill⟩ := hfill Cm Csep Eg κ η (12 * 4 ^ k) k hCm hEg hκ0 hη0
  have hσ1 : 40 * P₀.σ ≤ 1 := by linarith [he.s1, he.θγ, he.θpos, he.σpos]
  obtain ⟨d₁, hd₁, hsm⟩ := errB_small hσ hσ1 hκ0 0 Eg 0 le_rfl hEg le_rfl hη0
  have hdiv : Tendsto (fun n => R.D n / 2 ^ j) atTop atTop := R.top.atTop_div_const (by positivity)
  have hdT : Tendsto (fun n => dj (R.D n) j) atTop atTop := by
    refine tendsto_atTop_mono (fun n => dj_lower (R.D n) j) ?_
    exact tendsto_atTop_add_const_right _ _ hdiv
  have hAsm : ∀ᶠ n in atTop, (C₅ + 1) * R.D n ^ (-P₀.γ) ≤ A₀ := by
    have := (R.Dneg hγ).const_mul (C₅ + 1)
    rw [mul_zero] at this
    exact this.eventually_le_const hA₀
  filter_upwards [h17i, hcore, hAsm, hdT.eventually_ge_atTop d₀, hdT.eventually_ge_atTop d₁, hdiv.eventually_ge_atTop (2 * b₀)] with n g17 gc gA gd0 gd1 gb
  intro Q lam u ext hQN hQs hext hreg hu
  obtain ⟨hvolQ, o, Ex, hEx, gc⟩ := gc Q lam u ext hQN hQs hext hreg hu
  obtain ⟨Θ, -, hΘ1, hΘ2, g17⟩ := g17 o
  -- a phase outside the exceptional set
  obtain ⟨θ, hθ, hθE⟩ : ∃ θ ∈ Θ, θ ∉ Ex := by
    by_contra hcon
    push_neg at hcon
    exact absurd (hΘ2.trans (measure_mono hcon)) (not_le.2 hEx)
  obtain ⟨Qv, v1, v2, v3, v4, v5, Fs, dat, G, w1, w2, w3⟩ := g17 θ hθ
  obtain ⟨x1, x2, F, Zr, x3, x4⟩ := gc θ ⟨hΘ1 hθ, hθE⟩ Qv v1 v2 v3 v4 v5
  have hok := R.ok n
  have hsame := hok.same
  set S := R.S n with hS
  set D := R.D n with hD
  set a := aR S.P D with ha
  set d := dj D j with hd
  set T := a ^ 2 * d ^ 3 with hT
  have hD0 : 0 < D := by linarith [R.one n]
  have hd0 : 0 < d := by linarith
  have hd1' : 1 ≤ d := hd₀.trans gd0
  have haγ : a = D ^ (-P₀.γ) := by rw [ha]; unfold aR; rw [hsame.γ]
  have ha0 : 0 < a := by rw [haγ]; positivity
  have hT0 : 0 < T := by positivity
  have hb0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have hdb : D / 2 ^ j - b₀ ≤ d ∧ d ≤ D / 2 ^ j := ⟨dj_lower D j, (dj_le (by linarith)).1⟩
  have hdD : d ≤ D := hdb.2.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num)))
  have hDd : D ≤ 2 ^ (j + 1) * d := by
    have h1 : D / 2 ^ j ≤ 2 * d := by linarith [hdb.1]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [pow_succ]; linarith
  have hTκ : κ ^ 2 * d ^ (2 + 50 * P₀.σ) ≤ T := by
    have h1 : κ * d ^ (-P₀.γ) ≤ a := by
      rw [hκ, haγ, ← Real.mul_rpow (by positivity) hd0.le]
      exact Real.rpow_le_rpow_of_nonpos hD0 hDd (by linarith)
    calc κ ^ 2 * d ^ (2 + 50 * P₀.σ) ≤ κ ^ 2 * d ^ (3 - 2 * P₀.γ) := by gcongr <;> linarith [he.s1]
      _ = (κ * d ^ (-P₀.γ)) ^ 2 * d ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (d ^ (-P₀.γ)) 2, ← Real.rpow_mul hd0.le, mul_assoc, ← Real.rpow_natCast d 3, ← Real.rpow_add hd0]
        congr 2; push_cast; ring
      _ ≤ _ := by rw [hT]; gcongr
  have hTκ' : κ ^ 2 * d ^ (2 + 20 * P₀.σ) ≤ T := le_trans (by gcongr <;> linarith) hTκ
  have hloss := hsm d T gd1 hTκ'
  rw [zero_mul, zero_add] at hloss
  set An := (C₅ + Cξ * (Real.sqrt ω + ε')) * a with hAn
  have hAn0 : 0 ≤ An := by positivity
  have hAnle : An ≤ (C₅ + 1) * a := by rw [hAn]; gcongr
  -- the region around the core
  have hreg' : ∀ r, CoreRec S.P a ω (v i) Qv k hk r → lower (S.P.p * (Q.vol - (coreBox Qv k hk).vol) -
      (Ch * (12 * (C₅ + 1) ^ 2 + C₅) * (1 / 2) ^ k + Ch * C₅ * ω + η) * T) (Zr r) := by
    intro r hr
    obtain ⟨y1, y2⟩ := x3 r hr
    have h := hfill S D hok (R.prior n) (hRO n) d S.P.h₀ 1 An T _ _ (F r) (Zr r) gd0 hdD hok.d1.h0pos (by linarith [hok.d1.h0pos]) le_rfl (by norm_num) hAn0
      (hAnle.trans (by rw [haγ]; exact gA)) (by rw [hsame.σ]; exact hTκ) y1 y2
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    have hc : (((F r).nU + (F r).nV + (F r).nW : ℕ) : ℝ) ≤ 12 * 4 ^ k := by exact_mod_cast y1.card
    have e1 : (12 * 4 ^ k : ℝ) * (((C₅ + 1) * a) ^ 2 * (d / 2 ^ k) ^ 3) = 12 * (C₅ + 1) ^ 2 * (1 / 2) ^ k * T := by
      have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      rw [this, hT, one_div, inv_pow]; field_simp
    have e2 : (((F r).nU + (F r).nV + (F r).nW : ℕ) : ℝ) * (An ^ 2 * (d / 2 ^ k) ^ 3) ≤ 12 * (C₅ + 1) ^ 2 * (1 / 2) ^ k * T := by
      rw [← e1]; gcongr
    have e3 : C₅ * (ω + 1 / 2 ^ k) * T = C₅ * ω * T + C₅ * (1 / 2) ^ k * T := by rw [one_div_pow]; ring
    rw [e3]
    have := mul_le_mul_of_nonneg_left (add_le_add_right e2 (C₅ * ω * T + C₅ * (1 / 2) ^ k * T)) hCh
    linarith
  have hfin := x4 Fs dat G w1 (fun i' hi' => ⟨(w2 i' hi').1, (w2 i' hi').2.1, fun ts hts =>
      ⟨((w2 i' hi').2.2 ts hts).1, rcd_half _ _, ((w2 i' hi').2.2 ts hts).2.1, ((w2 i' hi').2.2 ts hts).2.2.1, ((w2 i' hi').2.2 ts hts).2.2.2⟩⟩) _ _
    (fun i' hi' ts hts => hreg' _ ⟨rcd_half _ _, ((w2 i' hi').2.2 ts hts).2.1, ((w2 i' hi').2.2 ts hts).2.2.1, ((w2 i' hi').2.2 ts hts).2.2.2⟩) w3
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff]
  -- final sum
  have hQc : a ^ 2 * (coreBox Qv k hk).vol * (qstar q (v i) + ω) ≤ a ^ 2 * Q.vol * (qstar q (v i) + ω) := by
    have : 0 ≤ qstar q (v i) + ω := add_nonneg (hqs (v i)) hω0.le
    gcongr
  have hTQ : T ≤ 2 * (a ^ 2 * Q.vol) := by
    have := mul_le_mul_of_nonneg_left hvolQ (sq_nonneg a)
    rw [hT]; linarith
  set Vq := a ^ 2 * Q.vol with hVq
  have hVq0 : 0 ≤ Vq := by linarith
  have hc1 : (Ch * (12 * (C₅ + 1) ^ 2 + C₅) * (1 / 2) ^ k + Ch * C₅ * ω + η) * T + η * T ≤ 3 * ε₁ / 16 * (2 * Vq) := by
    calc _ = (Ch * (12 * (C₅ + 1) ^ 2 + C₅) * (1 / 2) ^ k + Ch * C₅ * ω + 2 * η) * T := by ring
      _ ≤ (3 * ε₁ / 16) * T := by gcongr; rw [hη]; linarith
      _ ≤ _ := by gcongr
  have hc2 : Vq * ω ≤ Vq * (ε₁ / 8) := by gcongr
  have : 0 ≤ Vq * ε₁ := by positivity
  linarith

#print axioms D_17''g_of_citations
end FH.X
