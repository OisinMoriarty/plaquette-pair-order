/-
FH.DX_Grid17: `DR.Core_grid17v` split into two named parts and derived from them.
(1) `Field17`: a statement on the unit cube only (no kernel, no record, no side `D`): what Lemmas E.12, E.15(5), E.20, E.21 give for a flux
system with (E14) and total zero, read off on the cubes of one dyadic mesh (lines 3437-3448, 3460).
(2) `Grid_ports`: finite geometry at large `D` (lines 3448-3453: planes, D.6, D.13.1-D.13.5, balance in two steps, ports) and the gluing.
It receives the real balanced face data of (1) and asserts nothing about costs.
Proved here: (E14) for the limit of class-A records (the part of E.13 that is used, `E14_limitA`), the passage from the cost on the unit cube to
the budget of the grid at side `D`, and `Core_grid17v`.
-/
import FH.DX_D17
import FH.DX_D19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- the `8^j` cubes of the dyadic mesh -/
def cubes (j : ℕ) : Finset (ℕ × ℕ × ℕ) := Finset.range (2 ^ j) ×ˢ (Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ j))
/-- the cube of level `j` at the tile `(f, j, k1, k2)` (same order of coordinates as `ivl1` and `subBox`) -/
def cubeAt (f : Face) (j k1 k2 : ℕ) : ℕ × ℕ × ℕ := match f with
  | .x1lo => (0, k1, k2) | .x1hi => (2 ^ j - 1, k1, k2) | .x2lo => (k1, 0, k2) | .x2hi => (k1, 2 ^ j - 1, k2)
  | .tlo => (k1, k2, 0) | .thi => (k1, k2, 2 ^ j - 1)

/-- outward mean normal components `g k f` of a divergence-free field on the faces of the cubes, with boundary data `g_j = ℓ(P)/|P|`;
`b k` bounds the anchors of the cube, and on boundary cubes also the data of the next level (corner cells are split once). -/
structure CubeField (l : FluxSys_D) (j : ℕ) (g : ℕ × ℕ × ℕ → Face → ℝ) (b : ℕ × ℕ × ℕ → ℝ) : Prop where
  n1 : ∀ k ∈ cubes j, k.1 + 1 < 2 ^ j → g k .x1hi = -g (k.1 + 1, k.2.1, k.2.2) .x1lo
  n2 : ∀ k ∈ cubes j, k.2.1 + 1 < 2 ^ j → g k .x2hi = -g (k.1, k.2.1 + 1, k.2.2) .x2lo
  n3 : ∀ k ∈ cubes j, k.2.2 + 1 < 2 ^ j → g k .thi = -g (k.1, k.2.1, k.2.2 + 1) .tlo
  bal : ∀ k ∈ cubes j, ∑ f, g k f = 0
  bdry : ∀ T ∈ tilesAt j, g (cubeAt T.f j T.k1 T.k2) T.f = 4 ^ j * l T
  bnd : ∀ k ∈ cubes j, ∀ f, |g k f| ≤ b k
  bnd' : ∀ T ∈ tilesAt (j + 1), 4 ^ (j + 1) * |l T| ≤ b (cubeAt T.f j (T.k1 / 2) (T.k2 / 2))

/-- the exposed cubes: outside the first two layers, data within `ε'/4` of the slope `v_k` -/
def ExpCubes {N : ℕ} (j : ℕ) (g : ℕ × ℕ × ℕ → Face → ℝ) (v : Fin N → V3_D) (ε' : ℝ) (K : Finset (ℕ × ℕ × ℕ)) (kE : ℕ × ℕ × ℕ → Fin N) : Prop :=
  ∀ k ∈ K, k ∈ cubes j ∧ (2 ≤ k.1 ∧ k.1 + 3 ≤ 2 ^ j) ∧ (2 ≤ k.2.1 ∧ k.2.1 + 3 ≤ 2 ^ j) ∧ (2 ≤ k.2.2 ∧ k.2.2 + 3 ≤ 2 ^ j) ∧
    ∀ f, |g k f - f.dot (v (kE k))| ≤ ε' / 4

/-- **Field17** (continuum part). Order of choice as in the text: the bound `C₁` and the factor `Λ` first, then `M_v, ε₁`, then `ε'`, then the
list of slopes, then `j`. Exposed cubes cost `q*(v_k) + ε₁`, all other cubes `Λ b²`, per unit of volume. -/
def Field17 : Prop := ∀ q, E1 q → ∀ l, E14 l → tot l = 0 → ∀ C₁ : ℝ, Cmin q l < ENNReal.ofReal C₁ → ∀ Λ : ℝ, 0 ≤ Λ →
  ∃ Mv > 0, ∃ ε₁ > 0, ∀ ε' > 0, ∃ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) ∧
  ∀ j₁ : ℕ, ∃ j ≥ j₁, ∃ (g : ℕ × ℕ × ℕ → Face → ℝ) (b : ℕ × ℕ × ℕ → ℝ) (K : Finset (ℕ × ℕ × ℕ)) (kE : ℕ × ℕ × ℕ → Fin N),
    CubeField l j g b ∧ ExpCubes j g v ε' K kE ∧
    ∑ k ∈ K, (qstar q (v (kE k)) + ε₁) / 8 ^ j + Λ * ∑ k ∈ cubes j \ K, b k ^ 2 / 8 ^ j ≤ C₁

/-- **Grid_ports** (finite part and gluing). `C₀` is absolute (it is chosen before `Λ`). For fixed real data on a fixed mesh and every `κ > 0`
the grid exists for large `D` with anchors `≤ a(C₀ b + κ)`; every cube is used at most once. -/
def Grid_ports (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop) : Prop := ∃ C₀ : ℝ, 0 ≤ C₀ ∧
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ (N : ℕ) (v : Fin N → V3_D) (ε' : ℝ), 0 < ε' → ∀ j ≥ 3, ∀ (g : ℕ × ℕ × ℕ → Face → ℝ) (b : ℕ × ℕ × ℕ → ℝ) (K : Finset (ℕ × ℕ × ℕ))
      (kE : ℕ × ℕ × ℕ → Fin N), CubeField l j g b → ExpCubes j g v ε' K kE →
    ∃ (Nc : ℕ) (Hb Cm Eg Cs : ℝ), 0 ≤ Cm ∧ ∀ κ > 0, ∀ᶠ n in atTop, ∃ G : Grid17 N,
      let P := (R.S n).P; let D := R.D n; let a := aR P D
      Grid17Ok Pal P c D a ε' Hb Cm (max Csep Cs) j Nc v (Q n) (lam n) G ∧ DR.Glue17v (R.S n) D Eg G (Q n) (lam n) (ext n) ∧
      ∃ (cE : Fin G.nE → ℕ × ℕ × ℕ) (cU : Fin G.nU → ℕ × ℕ × ℕ) (cV : Fin G.nV → ℕ × ℕ × ℕ) (cW : Fin G.nW → ℕ × ℕ × ℕ),
        Function.Injective cE ∧ (∀ i, cE i ∈ K ∧ kE (cE i) = G.kE i ∧ (G.E i).vol ≤ (1 + κ) * (D ^ 3 / 8 ^ j)) ∧
        (∀ i, 0 ≤ b (cU i) ∧ G.JU i ≤ a * (C₀ * b (cU i) + κ)) ∧ (∀ i, 0 ≤ b (cV i) ∧ G.JV i ≤ a * (C₀ * b (cV i) + κ)) ∧
        (∀ i, 0 ≤ b (cW i) ∧ G.HW i ≤ a * (C₀ * b (cW i) + κ)) ∧
        ∀ w : ℕ × ℕ × ℕ → ℝ, (∀ k, 0 ≤ w k) →
          ∑ i, w (cU i) * (G.U i).s ^ 3 + ∑ i, w (cV i) * (G.V i).s ^ 3 + ∑ i, w (cW i) * (G.W i).s ^ 3 ≤
            ∑ k ∈ cubes j \ K, w k * (D ^ 3 / 8 ^ j)

theorem card_cubes (j : ℕ) : ((cubes j).card : ℝ) = 8 ^ j := by
  unfold cubes; rw [Finset.card_product, Finset.card_product, Finset.card_range]; push_cast
  rw [← mul_pow, ← mul_pow]; norm_num

theorem qstar_nonneg {q : V3_D → ℝ} (h : E1 q) (v : V3_D) : 0 ≤ qstar q v := by
  obtain ⟨_, cq, Cq, _, h⟩ := h
  have h0 : q 0 = 0 := by
    have := h 0
    have e : V3_D.sq 0 = 0 := by simp [V3_D.sq]
    rw [e, mul_zero, mul_zero] at this; linarith [this.1, this.2]
  unfold qstar
  by_cases hb : BddAbove (Set.range fun z : V3_D => dot3_D z v - q z)
  · have := le_ciSup hb 0
    simpa [dot3_D, h0] using this
  · rw [Real.iSup_of_not_bddAbove hb]

/-- the budget: real arithmetic -/
theorem budget {nE nU nV nW : ℕ} {ι : Type*} [DecidableEq ι] {K O : Finset ι} {cE : Fin nE → ι} {cU : Fin nU → ι} {cV : Fin nV → ι} {cW : Fin nW → ι}
    {pE : ι → ℝ} {b : ι → ℝ} {vE : Fin nE → ℝ} {sU JU : Fin nU → ℝ} {sV JV : Fin nV → ℝ} {sW JW : Fin nW → ℝ} {a κ C₀ Λ X : ℝ}
    (hX : 0 ≤ X) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hpE : ∀ k, 0 ≤ pE k) (hinj : Function.Injective cE)
    (hE : ∀ i, cE i ∈ K ∧ vE i ≤ (1 + κ) * X)
    (sU0 : ∀ i, 0 ≤ sU i) (sV0 : ∀ i, 0 ≤ sV i) (sW0 : ∀ i, 0 ≤ sW i)
    (hU : ∀ i, 0 ≤ JU i ∧ JU i ≤ a * (C₀ * b (cU i) + κ)) (hV : ∀ i, 0 ≤ JV i ∧ JV i ≤ a * (C₀ * b (cV i) + κ))
    (hW : ∀ i, 0 ≤ JW i ∧ JW i ≤ a * (C₀ * b (cW i) + κ))
    (hw : ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → ∑ i, w (cU i) * sU i ^ 3 + ∑ i, w (cV i) * sV i ^ 3 + ∑ i, w (cW i) * sW i ^ 3 ≤ ∑ k ∈ O, w k * X) :
    ∑ i, a ^ 2 * vE i * pE (cE i) + Λ * (∑ i, JU i ^ 2 * sU i ^ 3 + ∑ i, JV i ^ 2 * sV i ^ 3 + ∑ i, JW i ^ 2 * sW i ^ 3) ≤
      a ^ 2 * X * ((1 + κ) * ∑ k ∈ K, pE k + 2 * Λ * C₀ ^ 2 * ∑ k ∈ O, b k ^ 2 + 2 * Λ * κ ^ 2 * O.card) := by
  have h1 : ∑ i, a ^ 2 * vE i * pE (cE i) ≤ a ^ 2 * X * ((1 + κ) * ∑ k ∈ K, pE k) := by
    have : ∑ i, pE (cE i) ≤ ∑ k ∈ K, pE k := by
      rw [← Finset.sum_image (f := pE) (s := Finset.univ) (g := cE) (fun _ _ _ _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk; exact (hE i).1)
        fun k _ _ => hpE k
    calc _ ≤ ∑ i, a ^ 2 * ((1 + κ) * X) * pE (cE i) := Finset.sum_le_sum fun i _ => by
          have := (hE i).2; have := hpE (cE i); gcongr
      _ = a ^ 2 * ((1 + κ) * X) * ∑ i, pE (cE i) := by rw [Finset.mul_sum]
      _ ≤ a ^ 2 * ((1 + κ) * X) * ∑ k ∈ K, pE k := by gcongr
      _ = _ := by ring
  have key : ∀ {J s : ℝ} {k : ι}, 0 ≤ s → 0 ≤ J → J ≤ a * (C₀ * b k + κ) → J ^ 2 * s ^ 3 ≤ (a ^ 2 * (2 * C₀ ^ 2 * b k ^ 2 + 2 * κ ^ 2)) * s ^ 3 := by
    intro J s k hs h0 h
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc J ^ 2 ≤ (a * (C₀ * b k + κ)) ^ 2 := by gcongr
      _ = a ^ 2 * (C₀ * b k + κ) ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (C₀ * b k - κ)]
  have h2 := hw (fun k => a ^ 2 * (2 * C₀ ^ 2 * b k ^ 2 + 2 * κ ^ 2)) fun k => by positivity
  have h3 : ∑ i, JU i ^ 2 * sU i ^ 3 + ∑ i, JV i ^ 2 * sV i ^ 3 + ∑ i, JW i ^ 2 * sW i ^ 3 ≤
      ∑ k ∈ O, a ^ 2 * (2 * C₀ ^ 2 * b k ^ 2 + 2 * κ ^ 2) * X := by
    refine le_trans (add_le_add (add_le_add ?_ ?_) ?_) h2
    · exact Finset.sum_le_sum fun i _ => key (sU0 i) (hU i).1 (hU i).2
    · exact Finset.sum_le_sum fun i _ => key (sV0 i) (hV i).1 (hV i).2
    · exact Finset.sum_le_sum fun i _ => key (sW0 i) (hW i).1 (hW i).2
  have h4 : ∑ k ∈ O, a ^ 2 * (2 * C₀ ^ 2 * b k ^ 2 + 2 * κ ^ 2) * X = a ^ 2 * X * (2 * C₀ ^ 2 * ∑ k ∈ O, b k ^ 2 + 2 * κ ^ 2 * O.card) := by
    rw [Finset.mul_sum, mul_add, Finset.mul_sum]
    have : a ^ 2 * X * (2 * κ ^ 2 * O.card) = ∑ _k ∈ O, a ^ 2 * X * (2 * κ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_left h3 hΛ
  calc _ ≤ _ := add_le_add h1 h5
    _ = _ := by ring

/-- the limit fluxes of records in the class `𝒜(A₅)` satisfy (E14) with `α = σ`, `A = A₅` (Fatou, from test 5): part of E.13 -/
theorem E14_limitA (R : Run A P₀ c) (Q : ℕ → Box) (lam : ℕ → Record) (l : FluxSys_D) {A₅ Csep : ℝ}
    (hQ : ∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀) (ha : ∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n))
    (hl : FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l) : E14 l := by
  have he := R.exp
  refine ⟨additive_of_tendsto (F := fun n T => flux (R.S n).P (Q n) (lam n) T /
    (aR (R.S n).P (R.D n) * R.D n ^ 2)) (fun n T hT => ?_) hl, P₀.σ, A₅, he.σpos,
    by linarith [he.s1, he.θpos, he.θγ, he.σpos], fun J => ?_⟩
  · simp only [flux_additive (hQ n).2.1 (lam n) T hT, Finset.sum_div]
  have hBpos : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  obtain ⟨D₀, hD₀⟩ := lastLevel_tendsto hBpos J
  have hlim : Tendsto (fun n => ∑ j ∈ Finset.range J, (2 : ℝ) ^ (P₀.σ * j) * ∑ T ∈ tilesAt j,
      2 ^ j * (flux (R.S n).P (Q n) (lam n) T / (aR (R.S n).P (R.D n) * R.D n ^ 2)) ^ 2) atTop
      (𝓝 (∑ j ∈ Finset.range J, (2 : ℝ) ^ (P₀.σ * j) * ∑ T ∈ tilesAt j, 2 ^ j * l T ^ 2)) :=
    tendsto_finset_sum _ fun j _ => (tendsto_finset_sum _ fun T hT =>
      ((hl T (by obtain ⟨rfl, h⟩ := mem_tilesAt_D.1 hT; exact h)).pow 2).const_mul _).const_mul _
  -- smallness of the densities `F/r²` at the finitely many levels
  have hsmall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J, ∀ T ∈ tilesAt j,
      |flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2| ≤ 1 := by
    rw [Finset.eventually_all]; intro j _
    rw [Finset.eventually_all]; intro T hT
    obtain ⟨hTj, hTi⟩ := mem_tilesAt_D.1 hT
    have h1 := hl T (by rw [← hTj] at hTi; exact hTi)
    have h2 : Tendsto (fun n => R.D n ^ (-P₀.γ)) atTop (𝓝 0) := R.Dneg (by linarith [he.θpos, he.θγ])
    have h3 : Tendsto (fun n => flux (R.S n).P (Q n) (lam n) T / (aR (R.S n).P (R.D n) * R.D n ^ 2) *
        (R.D n ^ (-P₀.γ) * 4 ^ j)) atTop (𝓝 (l T * (0 * 4 ^ j))) := h1.mul (h2.mul_const _)
    rw [zero_mul, mul_zero] at h3
    have h4 := h3.abs
    rw [abs_zero] at h4
    filter_upwards [h4.eventually_le_const one_pos] with n hn
    have hD0 : 0 < R.D n := by linarith [R.one n]
    unfold aR at hn
    rw [(R.ok n).same.γ] at hn
    refine le_trans (le_of_eq ?_) hn
    congr 1
    unfold Tile.width
    rw [(hQ n).1, hTj]
    have : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have hp : 0 < R.D n ^ (-P₀.γ) := by positivity
    field_simp
  refine le_of_tendsto hlim ?_
  filter_upwards [hsmall, R.top.eventually_ge_atTop D₀] with n hs hDn
  have hsame := (R.ok n).same
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have hreg : ¬ Screened (R.S n).P ⊤ (Q n).s := by unfold Screened; rw [top_le_iff]; exact ENNReal.ofReal_ne_top
  have h5 := ((ha n).tests.2.2.2.2 hreg).1
  unfold test5 at h5
  have ep : 0 < aR (R.S n).P (R.D n) := by unfold aR; positivity
  have eT : TT (R.S n).P ⊤ (Q n).s = aR (R.S n).P (R.D n) ^ 2 * R.D n ^ 3 := by
    rw [(hQ n).1]; unfold TT aR; rw [amp_top _ (R.ok n).exp.p1pos _ hD0]
  have hT0 : 0 < TT (R.S n).P ⊤ (Q n).s := by rw [eT]; positivity
  rw [div_le_iff₀ hT0] at h5
  have hsub : (Finset.range J).biUnion tilesAt ⊆ allTiles (R.S n).P.B (Q n) := by
    unfold allTiles
    refine Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 ?_)
    have := hD₀ (Q n) (by rw [(hQ n).1]; exact hDn)
    rw [hsame.B]; omega
  have h6 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun T => ((Q n).s / T.width (Q n)) ^ (R.S n).P.σ *
    T.width (Q n) ^ 3 * hfun (flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2)) (fun T _ _ => by
      have : 0 < T.width (Q n) := by unfold Tile.width; rw [(hQ n).1]; positivity
      have h0 : 0 < (Q n).s := by rw [(hQ n).1]; exact hD0
      have := hfun_nonneg (flux (R.S n).P (Q n) (lam n) T / T.width (Q n) ^ 2)
      positivity)).trans h5
  rw [Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.2 fun T h1 h2 => hij (by
    rw [← (mem_tilesAt_D.1 h1).1, ← (mem_tilesAt_D.1 h2).1]))] at h6
  have e1 : (tolD17 (R.S n).P A₅).A5 = A₅ := rfl
  rw [e1] at h6
  rw [← mul_le_mul_iff_left₀ hT0]
  refine le_trans (le_of_eq ?_) h6
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hfun_small (hs j hj T hT)]
  obtain ⟨hTj, -⟩ := mem_tilesAt_D.1 hT
  rw [eT]
  unfold Tile.width
  rw [(hQ n).1, hTj, hsame.σ]
  have p2 : (0 : ℝ) < 2 ^ j := by positivity
  have e2 : R.D n / (R.D n / 2 ^ j) = 2 ^ j := by field_simp
  have e3 : ((2 : ℝ) ^ j) ^ P₀.σ = 2 ^ (P₀.σ * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [e2, e3]
  field_simp

set_option maxHeartbeats 1000000 in
/-- **`Core_grid17v` from its two parts.** -/
theorem Core_grid17v_of {cper C₃ Cq : ℝ} (hcper : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (hF : Field17)
    (hG : Grid_ports A P₀ c Pal Ok) : DR.Core_grid17v A P₀ c Pal Ok := by
  intro R hOk qj q hq Q lam ext A₅ Csep l hQ hcl hflux htot C₁ hC₁ Λ hΛ
  have hE1 : E1 q := by
    obtain ⟨_, _, h1, h2, _⟩ := h16 R hOk qj q hq
    exact ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩
  have hE14 : E14 l := E14_limitA R Q lam l (fun n => ⟨(hQ n).1, (hQ n).2.1⟩) (fun n => (hcl n).1) hflux
  obtain ⟨C₀, hC₀, hG⟩ := hG
  obtain ⟨C₂, hC₂0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC₁
  have hCC : C₂ < C₁ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₂0).1 h2
  obtain ⟨Mv, hMv, ε₁, hε₁, hF⟩ := hF q hE1 l hE14 htot C₂ h1 (2 * Λ * C₀ ^ 2) (by positivity)
  refine ⟨Mv, hMv, ε₁, hε₁, fun ε' hε' => ?_⟩
  obtain ⟨N, z, v, hzv, hF⟩ := hF ε' hε'
  refine ⟨N, z, v, hzv, fun j₁ => ?_⟩
  obtain ⟨j, hj, g, b, K, kE, hfld, hexp, hcost⟩ := hF (max j₁ 3)
  obtain ⟨Nc, Hb, Cm, Eg, Cs, hCm, hG⟩ := hG R hOk Q lam ext A₅ Csep l hQ hcl hflux htot N v ε' hε' j (le_trans (le_max_right _ _) hj)
    g b K kE hfld hexp
  refine ⟨j, le_trans (le_max_left _ _) hj, Nc, Hb, Cm, Eg, Cs, hCm, ?_⟩
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  set pE : ℕ × ℕ × ℕ → ℝ := fun k => qstar q (v (kE k)) + ε₁ with hpE
  have hpE0 : ∀ k, 0 ≤ pE k := fun k => add_nonneg (qstar_nonneg hE1 _) hε₁.le
  set Sg := (∑ k ∈ K, pE k) / 8 ^ j with hSg
  have hSg0 : 0 ≤ Sg := div_nonneg (Finset.sum_nonneg fun k _ => hpE0 k) h8.le
  obtain ⟨κ, hκ, hκ1⟩ : ∃ κ > 0, κ * Sg + 2 * Λ * κ ^ 2 ≤ C₁ - C₂ := by
    have hd : 0 < C₁ - C₂ := by linarith
    refine ⟨min 1 ((C₁ - C₂) / (Sg + 2 * Λ + 1)), lt_min one_pos (by positivity), ?_⟩
    set κ := min 1 ((C₁ - C₂) / (Sg + 2 * Λ + 1))
    have k0 : 0 < κ := lt_min one_pos (by positivity)
    have k1 : κ ≤ 1 := min_le_left _ _
    have k2 : κ * (Sg + 2 * Λ + 1) ≤ C₁ - C₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have k3 : κ ^ 2 ≤ κ := by nlinarith
    have k4 : 2 * Λ * κ ^ 2 ≤ 2 * Λ * κ := by gcongr
    nlinarith
  filter_upwards [hG κ hκ] with n hn
  obtain ⟨G, hok, hglue, cE, cU, cV, cW, hinj, h1E, h1U, h1V, h1W, hw⟩ := hn
  refine ⟨G, hok, hglue, ?_⟩
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have hs : ∀ {W : Box}, CellOk c (R.D n) j W → 0 ≤ W.s := fun h => le_trans (by positivity) h.2.1
  have hb := budget (vE := fun i => (G.E i).vol) (sU := fun i => (G.U i).s) (sV := fun i => (G.V i).s) (sW := fun i => (G.W i).s)
    (a := aR (R.S n).P (R.D n)) (X := R.D n ^ 3 / 8 ^ j) (by positivity) hκ.le hΛ hpE0 hinj (fun i => ⟨(h1E i).1, (h1E i).2.2⟩)
    (fun i => hs (hok.regular i).1) (fun i => hs (hok.inherited i).1) (fun i => hs (hok.raw i).1)
    (fun i => ⟨(abs_nonneg _).trans ((hok.regular i).2.1 .tlo), (h1U i).2⟩) (fun i => ⟨(hok.inherited i).2.1, (h1V i).2⟩)
    (fun i => ⟨(hok.raw i).2.2.1, (h1W i).2⟩) hw
  have e1 : ∀ i, pE (cE i) = qstar q (v (G.kE i)) + ε₁ := fun i => by simp only [hpE, (h1E i).2.1]
  simp only [e1] at hb
  refine hb.trans ?_
  have hc : ((cubes j \ K).card : ℝ) ≤ 8 ^ j := by
    rw [← card_cubes]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  rw [← Finset.sum_div, ← Finset.sum_div] at hcost
  have hT : aR (R.S n).P (R.D n) ^ 2 * (R.D n ^ 3 / 8 ^ j) = TR (R.S n).P (R.D n) / 8 ^ j := by unfold TR; ring
  have hTp : 0 ≤ TR (R.S n).P (R.D n) := by unfold TR aR; positivity
  rw [hT]
  set SO := ∑ k ∈ cubes j \ K, b k ^ 2
  calc TR (R.S n).P (R.D n) / 8 ^ j * ((1 + κ) * ∑ k ∈ K, pE k + 2 * Λ * C₀ ^ 2 * SO + 2 * Λ * κ ^ 2 * (cubes j \ K).card)
      ≤ TR (R.S n).P (R.D n) / 8 ^ j * ((1 + κ) * ∑ k ∈ K, pE k + 2 * Λ * C₀ ^ 2 * SO + 2 * Λ * κ ^ 2 * 8 ^ j) := by gcongr
    _ = TR (R.S n).P (R.D n) * ((Sg + 2 * Λ * C₀ ^ 2 * (SO / 8 ^ j)) + (κ * Sg + 2 * Λ * κ ^ 2)) := by rw [hSg]; field_simp; ring
    _ ≤ TR (R.S n).P (R.D n) * (C₂ + (C₁ - C₂)) := by gcongr
    _ = _ := by ring

#print axioms E14_limitA
#print axioms Core_grid17v_of
end FH
