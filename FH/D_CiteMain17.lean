/-
FH.D_CiteMain17: Theorem D.17 as an application of D.14, D.17″, D.8/D.8′ (through `raw_cell`), Operation A (in the form
in which it is used, `OpA'`), and ONE named core, `Core_grid17`: the macroscopic field, the grid with its balanced
integer data, and the gluing over seams. The core contains no lower bound for any kernel; every analytic hypothesis of
the cited statements (sides, `J ≤ h_*`, `H_a ≤ c`, tests of the root record, good root tiles, terminal and visited sums,
the class `r ≤ d`, the ratio in Operation A) is discharged here.
-/
import FH.D_Cite17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- cells of the grid of D.17 at one side `D`; `t ∈ Sl` are the crossing times on all internal faces. -/
structure Grid17 (N : ℕ) where
  m : ℕ
  Sl : Set (Fin m → ℝ)
  /-- exposed cells (inside some `G_k`) -/
  nE : ℕ
  E : Fin nE → Box
  rE : Fin nE → (Fin m → ℝ) → Record
  kE : Fin nE → Fin N
  uE : Fin nE → Face → ℝ
  /-- other regular cells -/
  nU : ℕ
  U : Fin nU → Box
  rU : Fin nU → (Fin m → ℝ) → Record
  uU : Fin nU → Face → ℝ
  JU : Fin nU → ℝ
  /-- second-layer cells, with inherited faces -/
  nV : ℕ
  V : Fin nV → Box
  rV : Fin nV → (Fin m → ℝ) → Record
  JV : Fin nV → ℝ
  /-- first-layer cells, with raw faces; `emb` sends a raw tile to the tile of the root record -/
  nW : ℕ
  W : Fin nW → Box
  rW : Fin nW → (Fin m → ℝ) → Record
  I : Fin nW → Finset Face
  uW : Fin nW → Face → ℝ
  HW : Fin nW → ℝ
  emb : Fin nW → Tile → Tile

/-- the raw tiles of `W` are tiles of the root box. R4: sites and words on temporal tiles only, as in `RawFrom` -/
def RawEmb (B : ℕ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) (emb : Tile → Tile) : Prop :=
  ∀ T ∈ allTiles B W, T.f ∈ I → emb T ∈ allTiles B Q ∧ (emb T).f = T.f ∧ (emb T).region Q = T.region W ∧
    (emb T).width Q = T.width W ∧ onTile Q lam (emb T) = onTile W lamW T ∧ (T.f.temporal = true → (emb T).sites Q = T.sites W) ∧
    ∀ x ∈ T.sites W, (T.f = .tlo → lam.wlo x = lamW.wlo x) ∧ (T.f = .thi → lam.whi x = lamW.whi x)

/-- cell perturbation at most `k₀/2 + 4c_P` (D.13.2: planes move by at most `c_P`), side between `2^{-j-1}D` and
`2^{-j}D` (corner cells are split once). -/
def CellOk (c : DConst) (D : ℝ) (j : ℕ) (Q : Box) : Prop :=
  Q.IsNearCube (c.k₀ / 2 + 4 * c.cP) ∧ D / 2 ^ (j + 1) ≤ Q.s ∧ Q.s ≤ D / 2 ^ j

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
      (∀ b ∈ (G.rW i t).added, b ∈ lam.added) ∧ SepStd P Csep Q lam (G.W i) (G.rW i t) (G.I i)
  inj : ∀ i i' T T', T ∈ allTiles P.B (G.W i) → T.f ∈ G.I i → T' ∈ allTiles P.B (G.W i') → T'.f ∈ G.I i' →
    G.emb i T = G.emb i' T' → i = i' ∧ T = T'

/-- gluing over the seams, with loss `Eg·D²(1+log D)²`: positivity, one integration per crossing, Lemma B.7(1). -/
def Glue17 (S : State) (D Eg : ℝ) {N : ℕ} (G : Grid17 N) (Q : Box) (lam : Record) (ext : Ext) : Prop :=
  ∀ (xE : Fin G.nE → ℝ) (xU : Fin G.nU → ℝ) (xV : Fin G.nV → ℝ) (xW : Fin G.nW → ℝ),
    (∀ t ∈ G.Sl, (∀ i e, Ext.fits (G.E i) (G.rE i t) e → lower (xE i) (Zfree S 0 e (G.E i) (G.rE i t))) ∧
      (∀ i e, Ext.fits (G.U i) (G.rU i t) e → lower (xU i) (Zfree S 0 e (G.U i) (G.rU i t))) ∧
      (∀ i e, Ext.fits (G.V i) (G.rV i t) e → lower (xV i) (Zfree S 0 e (G.V i) (G.rV i t))) ∧
      (∀ i e, Ext.fits (G.W i) (G.rW i t) e → lower (xW i) (Zfree S 0 e (G.W i) (G.rW i t)))) →
    lower (∑ i, xE i + ∑ i, xU i + ∑ i, xV i + ∑ i, xW i - Eg * (D ^ 2 * (1 + Real.log D) ^ 2)) (Zfree S 0 ext Q lam)

/-- **Core_grid17**. Stands for lines 3440–3464 of the proof of D.17 without the costs of the cells:
"Weak normal", "Approximation" (Lemmas E.12, E.13, E.15(5), E.20, E.21), "Grid" (1), (2) and "Layers at the true wall"
(Lemmas D.6, D.13), and "Gluing as in Theorem D.14". For any cost factor `Λ` fixed before (it is `C·L_*` in the text) the
field cost of the grid is at most `C₁ T`: exposed cells at `q*(v_k)+ε₁`, all other cells at `Λ·(anchor)²·volume`.
Order as in the text: `Λ`; `M_v, ε₁`; `ε'` (from D.17″); the list of slopes; `j₁`; `j`; `D`. -/
def Core_grid17 (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).fits (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C₁ : ℝ, Cmin q l < ENNReal.ofReal C₁ → ∀ Λ : ℝ, 0 ≤ Λ → ∃ Mv > 0, ∃ ε₁ > 0, ∀ ε' > 0,
    ∃ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) ∧
    ∀ j₁ : ℕ, ∃ j ≥ j₁, ∃ (Nc : ℕ) (Hb Cm Eg Cs : ℝ), 0 ≤ Cm ∧ ∀ᶠ n in atTop, ∃ G : Grid17 N,
      let P := (R.S n).P; let D := R.D n; let a := aR P D
      Grid17Ok Pal P c D a ε' Hb Cm (max Csep Cs) j Nc v (Q n) (lam n) G ∧ Glue17 (R.S n) D Eg G (Q n) (lam n) (ext n) ∧
      ∑ i, a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁) +
        Λ * (∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 + ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 + ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3) ≤
        C₁ * TR P D

/-! ## Lemmas -/

theorem RawEmb.rawFrom {B : ℕ} {Q W : Box} {lam lamW : Record} {I : Finset Face} {emb : Tile → Tile}
    (h : RawEmb B Q lam W lamW I emb) : RawFrom B Q lam W lamW I := fun T hT hI => ⟨emb T, h T hT hI⟩

/-- a good tile has `|F_P| ≤ h r_P²` ("in both cases", line 3192) -/
theorem flux_le_of_good {P : Params} {h : ℝ} {Q : Box} {lam : Record} {T : Tile} (hg : ¬ Bad P h Q lam T) :
    |flux P Q lam T| ≤ h * T.width Q ^ 2 := by
  unfold Bad at hg
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht] at hg
    exact not_lt.1 (not_or.1 (not_or.1 hg).2).1
  · rw [if_neg ht] at hg
    replace hg := fun θ => not_or.1 (not_exists.1 hg θ)
    -- a threshold after all actions
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ b ∈ onTile Q lam T, b.t < θ := by
      obtain ⟨M, hM⟩ := (((onTile Q lam T).map (·.t)).toFinset : Set ℝ).toFinite.bddAbove
      exact ⟨M + 1, fun b hb => by
        have : b.t ≤ M := hM (by simpa using ⟨b, hb, rfl⟩)
        linarith⟩
    have h1 := not_lt.1 (hg θ).1
    rw [List.filter_eq_self.2 fun b hb => by simpa using hθ b hb] at h1
    have : flux P Q lam T = -(sumDn (onTile Q lam T) : ℝ) := by
      unfold flux
      cases hf : T.f <;> simp_all [Face.temporal]
    rw [this, abs_neg]; exact h1

/-- the visited sums of all first-layer cells together: at most `A₅2^{-σj}T` -/
theorem rawSum_total {P : Params} (he : ExpOk P) (hd : D1 P c) {A₅ Csep : ℝ} {Q : Box} {lam : Record}
    (hA : ClassA P A₅ Csep Q lam) (hB : (P.B : ℝ) ≤ Q.s) (j : ℕ) {n : ℕ} (W : Fin n → Box) (rW : Fin n → Record)
    (I : Fin n → Finset Face) (emb : Fin n → Tile → Tile) (hemb : ∀ i, RawEmb P.B Q lam (W i) (rW i) (I i) (emb i))
    (hinj : ∀ i i' T T', T ∈ allTiles P.B (W i) → T.f ∈ I i → T' ∈ allTiles P.B (W i') → T'.f ∈ I i' →
      emb i T = emb i' T' → i = i' ∧ T = T') (hWs : ∀ i, 0 ≤ (W i).s ∧ (W i).s ≤ Q.s / 2 ^ j) :
    ∑ i, rawSum P (2 * P.h₀) (W i) (rW i) (I i) ≤ A₅ * (2 : ℝ) ^ (-(P.σ * j)) * TT P ⊤ Q.s := by
  classical
  have hBp : 0 < P.B := by
    obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hQ0 : 0 < Q.s := lt_of_lt_of_le (by exact_mod_cast hBp) hB
  set F : Fin n → Finset Tile := fun i =>
    (allTiles P.B (W i)).filter (fun T => T.f ∈ I i ∧ ¬ Bad P (2 * P.h₀) (W i) (rW i) T) with hF
  have hm : ∀ i T, T ∈ F i → T ∈ allTiles P.B (W i) ∧ T.f ∈ I i ∧ ¬ Bad P (2 * P.h₀) (W i) (rW i) T := fun i T hT => by
    simpa [hF] using hT
  have e1 : ∀ i T, T ∈ F i → flux P Q lam (emb i T) = flux P (W i) (rW i) T ∧ (emb i T).width Q = T.width (W i) := by
    intro i T hT
    obtain ⟨h1, h2, -⟩ := hm i T hT
    obtain ⟨-, g2, -, g4, g5, g6, g7⟩ := hemb i T h1 h2
    exact ⟨(flux_of_raw g2 g5 g6 g7).1, g4⟩
  have hinj' : Set.InjOn (fun p : (_ : Fin n) × Tile => emb p.1 p.2) (Finset.univ.sigma F) := by
    rintro ⟨i, T⟩ hp ⟨i', T'⟩ hp' h
    have h1 := hm i T (Finset.mem_sigma.1 hp).2
    have h2 := hm i' T' (Finset.mem_sigma.1 hp').2
    obtain ⟨rfl, rfl⟩ := hinj i i' T T' h1.1 h1.2.1 h2.1 h2.2.1 h
    rfl
  have e2 : ∑ i, rawSum P (2 * P.h₀) (W i) (rW i) (I i) =
      ∑ T ∈ (Finset.univ.sigma F).image (fun p => emb p.1 p.2), flux P Q lam T ^ 2 / T.width Q := by
    rw [Finset.sum_image hinj', Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rawSum
    refine Finset.sum_congr (by simp only [hF]) fun T hT => ?_
    have hT' : T ∈ F i := by simpa [hF] using hT
    rw [(e1 i T hT').1, (e1 i T hT').2]
  rw [e2]
  refine visited_sum he hd hA hB j _ ?_ ?_
  · intro T hT
    obtain ⟨⟨i, T₀⟩, hp, rfl⟩ := Finset.mem_image.1 hT
    have h1 := hm i T₀ (Finset.mem_sigma.1 hp).2
    exact (hemb i T₀ h1.1 h1.2.1).1
  · intro T hT
    obtain ⟨⟨i, T₀⟩, hp, rfl⟩ := Finset.mem_image.1 hT
    have h1 := hm i T₀ (Finset.mem_sigma.1 hp).2
    obtain ⟨g1, g2⟩ := e1 i T₀ (Finset.mem_sigma.1 hp).2
    refine ⟨?_, by simp only; rw [g1, g2]; exact flux_le_of_good h1.2.2⟩
    by_contra hlt
    push_neg at hlt
    have h3 : (emb i T₀).width Q ≤ Q.s / 2 ^ j := by
      rw [g2]
      refine le_trans ?_ (hWs i).2
      unfold Tile.width
      exact div_le_self (hWs i).1 (one_le_pow₀ (by norm_num))
    unfold Tile.width at h3
    rw [div_le_div_iff_of_pos_left hQ0 (by positivity) (by positivity)] at h3
    have : (2 : ℝ) ^ (emb i T₀).j < 2 ^ j := pow_lt_pow_right₀ (by norm_num) hlt
    linarith

/-- bad raw volume of one first-layer cell: at most the allowance of test 6 -/
theorem badVol_le {P : Params} (hd : D1 P c) {A₅ Csep : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face}
    {emb : Tile → Tile} (hA : ClassA P A₅ Csep Q lam) (hB : (P.B : ℝ) ≤ Q.s)
    (hemb : RawEmb P.B Q lam W lamW I emb)
    (hinj : ∀ T T', T ∈ allTiles P.B W → T.f ∈ I → T' ∈ allTiles P.B W → T'.f ∈ I → emb T = emb T' → T = T') :
    badVol P (2 * P.h₀) W lamW I ≤ 2 * Q.s ^ (-10 * P.σ) * TT P ⊤ Q.s := by
  classical
  have hBp : 0 < P.B := by
    obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hscr : ¬ Screened P ⊤ Q.s := by unfold Screened; rw [top_le_iff]; exact ENNReal.ofReal_ne_top
  have h6 := (hA.tests.2.2.2.2 hscr).2.1.2
  refine le_trans ?_ h6
  unfold badVol
  have e : ∀ T ∈ (allTiles P.B W).filter (fun T => T.f ∈ I ∧ Bad P (2 * P.h₀) W lamW T),
      T.width W ^ 3 = (emb T).width Q ^ 3 := fun T hT => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hT
    rw [(hemb T h1 h2).2.2.2.1]
  rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := fun T : Tile => T.width Q ^ 3) (g := emb) fun T hT T' hT' h =>
    hinj T T' (Finset.mem_filter.1 hT).1 (Finset.mem_filter.1 hT).2.1 (Finset.mem_filter.1 hT').1 (Finset.mem_filter.1 hT').2.1 h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_
  · obtain ⟨T₀, h0, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h0
    obtain ⟨g1, g2, -, g4, g5, g6, g7⟩ := hemb T₀ h1 h2
    exact Finset.mem_filter.2 ⟨g1, bad_of_raw g2 g4 g5 g6 g7 h3⟩
  · have := width_ge hBp hB (Finset.mem_filter.1 hT).1
    have : (0 : ℝ) ≤ T.width Q := le_trans (by positivity) this
    positivity

/-- `D²(1+log D)² = o(T)` -/
theorem log2_small (R : Run A P₀ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, R.D n ^ 2 * (1 + Real.log (R.D n)) ^ 2 ≤ ε * R.D n ^ (3 - 2 * P₀.γ) := by
  have he := R.exp
  have hg : 0 < (1 - 2 * P₀.γ) / 2 := by linarith [he.s1, he.σpos]
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 - 2 * P₀.γ) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-((1 - 2 * P₀.γ) / 2))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hg
  have h3 := (h2.add h1).comp R.top
  rw [add_zero] at h3
  filter_upwards [h3.eventually_le_const (Real.sqrt_pos.2 hε)] with n hn
  have hD := R.one n
  have hD0 : 0 < R.D n := by linarith
  set y := R.D n ^ ((1 - 2 * P₀.γ) / 2) with hy
  have hy0 : 0 < y := by positivity
  simp only [Function.comp] at hn
  rw [Real.rpow_neg hD0.le, ← hy, ← one_div, ← add_div, div_le_iff₀ hy0] at hn
  have hl := Real.log_nonneg hD
  have h4 : (1 + Real.log (R.D n)) ^ 2 ≤ ε * y ^ 2 := by
    calc _ ≤ (Real.sqrt ε * y) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hε.le]
  have h5 : R.D n ^ 2 * y ^ 2 = R.D n ^ (3 - 2 * P₀.γ) := by
    rw [hy, ← Real.rpow_natCast (R.D n ^ ((1 - 2 * P₀.γ) / 2)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast (R.D n) 2,
      ← Real.rpow_add hD0]
    congr 1; push_cast; ring
  calc _ ≤ R.D n ^ 2 * (ε * y ^ 2) := by gcongr
    _ = ε * (R.D n ^ 2 * y ^ 2) := by ring
    _ = _ := by rw [h5]

theorem near_of_core {P : Params} (hd : D1 P c) {Q : Box} (hQ : Q.IsNearCube (c.k₀ / 2 + 4 * c.cP)) (hs : 16 * c.k₀ ≤ Q.s) : Near c Q := by
  have hk0 : 10 * c.cP ≤ c.k₀ := by linarith [hd.k0, hd.BcP, hd.cPb, show (0:ℝ) < b₀ by norm_num [b₀]]
  have hcP : (0 : ℝ) ≤ c.cP := le_trans (by positivity) hd.cPb
  have hK : c.k₀ / 2 + 4 * c.cP ≤ Kn c Q.s := by
    unfold Kn
    exact le_min (by linarith) (by linarith)
  obtain ⟨q1, q2, q3, q4⟩ := hQ
  exact ⟨q1, q2.trans hK, q3.trans hK, q4.trans hK⟩

open Classical in
/-- `rawSum` written on the root record (so it does not depend on the crossing times) -/
def rootSum (P : Params) (h : ℝ) (Q : Box) (lam : Record) (W : Box) (I : Finset Face) (emb : Tile → Tile) : ℝ :=
  ∑ T ∈ (allTiles P.B W).filter (fun T => T.f ∈ I ∧ ¬ Bad P h Q lam (emb T)), flux P Q lam (emb T) ^ 2 / (emb T).width Q

theorem rawSum_eq {P : Params} {h : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face} {emb : Tile → Tile}
    (hemb : RawEmb P.B Q lam W lamW I emb) : rawSum P h W lamW I = rootSum P h Q lam W I emb := by
  classical
  unfold rawSum rootSum
  have hb : ∀ T ∈ allTiles P.B W, T.f ∈ I → (Bad P h W lamW T ↔ Bad P h Q lam (emb T)) := fun T h1 h2 => by
    obtain ⟨-, g2, -, g4, g5, g6, g7⟩ := hemb T h1 h2
    exact bad_iff_raw g2 g4 g5 g6 g7
  have e : (allTiles P.B W).filter (fun T => T.f ∈ I ∧ ¬ Bad P h W lamW T) =
      (allTiles P.B W).filter (fun T => T.f ∈ I ∧ ¬ Bad P h Q lam (emb T)) :=
    Finset.filter_congr fun T hT => by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hb T hT h1).2 h3)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ((hb T hT h1).1 h3)⟩
  rw [e]
  refine Finset.sum_congr rfl fun T hT => ?_
  obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hT
  obtain ⟨-, g2, -, g4, g5, g6, g7⟩ := hemb T h1 h2
  rw [(flux_of_raw g2 g5 g6 g7).1, g4]

set_option maxHeartbeats 4000000 in
/-- **Theorem D.17 from its citations.** -/
theorem D_17_of_citations (h14 : D_14 A P₀ c Pal) (h17 : D_17'' A P₀ c Pal) (h8 : D_8' P₀ c Pal) (hA : OpA' P₀ c Pal)
    (hcore : Core_grid17 A P₀ c Pal) : D_17 A P₀ c := by
  intro R qj q hq Q lam ext A₅ Csep l hQ hcl hflux htot C hC
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hraw := raw_cell h14 h8
  have h14' := h14
  obtain ⟨L, hL, h14⟩ := h14
  obtain ⟨cH, hcH, K, hK, hraw⟩ := hraw
  obtain ⟨C', hC', cA, hcA, hA⟩ := hA
  obtain ⟨C₁, hC₁0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC
  have hCC : C₁ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₁0).1 h2
  set δ := C - C₁ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Λ := L + C' * L + 2 * K with hΛ
  obtain ⟨Mv, hMv, ε₁, hε₁, hcore⟩ := hcore R qj q hq Q lam ext A₅ Csep l hQ hcl hflux htot C₁ h1 Λ (by positivity)
  obtain ⟨ε', hε', h17⟩ := D17_exposed h17 Mv hMv ε₁ hε₁
  obtain ⟨N, z, v, hzv, hcore⟩ := hcore ε' hε'
  obtain ⟨j₁, h17⟩ := h17 R qj q hq N z v hzv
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
  obtain ⟨C'', O, hA⟩ := hA Cm hCm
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
  have hζD : ∀ᶠ n in atTop, R.D n ^ P₀.ζ ≤ R.D n / 2 ^ (j + 1) := by
    filter_upwards [rpow_small R he.ζlt (show (0:ℝ) < 1 / 2 ^ (j + 1) by positivity)] with n hn
    rw [Real.rpow_one] at hn
    calc _ ≤ _ := hn
      _ = _ := by ring
  filter_upwards [hcore, h17 j (le_trans (le_max_left _ _) hj), hHb c.hstar hst, hHb cH hcH, hHb cA hcA,
    hdiv.eventually_ge_atTop (16 * c.k₀ + P₀.B), R.top.eventually_ge_atTop (L₀ + 16 * c.k₀ + P₀.B), hζD,
    rpow_small R (show 2 + 20 * P₀.σ < 3 - 2 * P₀.γ by linarith [he.s1]) hη'0, log2_small R hη'0,
    terminals_small R rs hη₂0] with n hG hexp hJ1 hJ2 hJ3 hs1 hs2 hs3 her1 her2 hterm
  obtain ⟨G, hG, hglue, hbud⟩ := hG
  have hok := R.ok n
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
  have hratio : ∀ w ≤ D, RatioBelow c Pal S L w := fun w hw Q' lam' v' J e r1 r2 r3 r4 r5 r6 r7 =>
    h14 S D hok (R.prior n) Q' lam' v' J e r1 r2 (r3.le.trans hw) r4 r5 r6 r7
  set X := D ^ (2 + 20 * P₀.σ) with hX
  set Y := D ^ 2 * (1 + Real.log D) ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set root : Fin G.nW → ℝ := fun i => rootSum S.P (2 * S.P.h₀) (Q n) (lam n) (G.W i) (G.I i) (G.emb i) with hroot
  -- exposed cells
  have bE : ∀ t ∈ G.Sl, ∀ i e, Ext.fits (G.E i) (G.rE i t) e →
      lower (S.P.p * (G.E i).vol - a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁)) (Zfree S 0 e (G.E i) (G.rE i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4, g5⟩ := hG.exposed i
    exact hexp (G.kE i) (G.E i) (G.rE i t) (G.uE i) e g1 g2 g3 hfit (g5 t ht) g4
  -- regular cells, by (P5)
  have bU : ∀ t ∈ G.Sl, ∀ i e, Ext.fits (G.U i) (G.rU i t) e →
      lower (S.P.p * (G.U i).vol - (L * (G.JU i ^ 2 * (G.U i).s ^ 3) + L * X)) (Zfree S 0 e (G.U i) (G.rU i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.regular i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := h14 S D hok (R.prior n) (G.U i) (G.rU i t) (G.uU i) (G.JU i) e w1 w2 w3 hfit (g4 t ht) g2
      (g3.trans (by rw [haγ]; exact hJ1))
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left (hpw _ w4 w3) hL.le
    unfold Wc; linarith
  -- inherited cells, by Operation A
  have bV : ∀ t ∈ G.Sl, ∀ i e, Ext.fits (G.V i) (G.rV i t) e →
      lower (S.P.p * (G.V i).vol - (C' * L * (G.JV i ^ 2 * (G.V i).s ^ 3) + C' * L * X + (C' * L * |C''| + |O|) * Y))
        (Zfree S 0 e (G.V i) (G.rV i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.inherited i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := hA S hok (G.V i) (G.rV i t) (G.JV i) L e w1 w2 hfit (g4 t ht) g2 (g3.trans (by rw [haγ]; exact hJ3)) hL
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
  have bW : ∀ t ∈ G.Sl, ∀ i e, Ext.fits (G.W i) (G.rW i t) e →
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
    have key := hraw S D hok (R.prior n) (2 * S.P.h₀) 2 (Q n) (G.W i) (lam n) (G.rW i t) (G.I i) (G.uW i) (G.HW i) (G.HW i)
      (G.HW i) S.P.ζ (2 * (Q n).s ^ (-10 * S.P.σ) * TT S.P ⊤ (Q n).s) (TT S.P ⊤ (Q n).s) e
      (by linarith [hok.d1.h0pos]) le_rfl (by norm_num) le_rfl (by rw [hQs]; linarith) (by rw [hQs]; exact w3) hQs.le hQN w1 w2
      hfit g5 (Or.inl rfl) r1 (by rw [hQs] at r1 ⊢; positivity) r2 f5.rawFrom r3 hsep f7 r5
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

/-- Theorem D.19 with D.17 replaced by its citations: two cores remain, `Core_grid17` and `Core_placement`. -/
theorem D_19_of_all {cper C₃ Cq : ℝ} (hcper : 0 < cper) (h16 : D_16_i A P₀ c cper C₃ Cq) (h157 : E_15_7) (h18 : D_18 P₀ c)
    (h14 : D_14 A P₀ c Pal) (h17 : D_17'' A P₀ c Pal) (h8 : D_8' P₀ c Pal) (hA : OpA' P₀ c Pal)
    (hgrid : Core_grid17 A P₀ c Pal) (hpl : Core_placement P₀ c) : D_19 A P₀ c :=
  D_19_of_citations hcper h16 h157 h18 (D_17_of_citations h14 h17 h8 hA hgrid) hpl

#print axioms D_19_of_all
#print axioms rawSum_total
#print axioms badVol_le
#print axioms log2_small
#print axioms D_17_of_citations
end FH
