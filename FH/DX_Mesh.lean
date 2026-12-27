/-
FH.DX_Mesh: Lemma D.13 of the working text.md (lines 3301-3330). Items 1 and 2 are proved (they are arithmetic of planes), the
measure bound of item 5 is proved for finitely many moving planes, items 4 and 5 are stated. Item 3 is `D_13_3` in DX_Torus.
-/
import FH.DX_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette)

/-- **D.13.1 in one direction** (line 3302). `W` occupies `[lo, lo+L]`, `|L - s| ≤ k₀`; `d` is a multiple of the period `per`
nearest to `s/M`; `φ` is the common phase. There are planes `x 0..x M`: the ends of `W`, inner cells of length exactly `d` at the
phase `φ + per·ℤ`, outer cells within `½k₀ + per(M+1)` of `d`, plane `i` within `k₀ + per(M+1)` of `lo + iL/M`. The time direction
is literally this statement; in a spatial direction `lo, L, φ` are integers and so are the planes (`int`). -/
def D_13_1 : Prop := ∀ (M : ℕ), 3 ≤ M → ∀ (per : ℕ), 0 < per → ∀ (lo L s d φ k₀ : ℝ), |L - s| ≤ k₀ →
  (∃ i : ℤ, d = i * per) → |d - s / M| ≤ per / 2 → ∃ x : ℕ → ℝ, x 0 = lo ∧ x M = lo + L ∧
    (∀ i, 1 ≤ i → i + 1 < M → x (i + 1) - x i = d) ∧ (∀ i, 1 ≤ i → i < M → ∃ k : ℤ, x i = φ + k * per) ∧
    (|x 1 - x 0 - d| ≤ k₀ / 2 + per * (M + 1)) ∧ (|x M - x (M - 1) - d| ≤ k₀ / 2 + per * (M + 1)) ∧
    (∀ i ≤ M, |x i - (lo + i * L / M)| ≤ k₀ / 2 + per * (M / 4 + 1)) ∧
    ((∃ i : ℤ, lo = i) → (∃ i : ℤ, L = i) → (∃ i : ℤ, φ = i) → ∀ i ≤ M, ∃ k : ℤ, x i = k)

theorem D_13_1_proof : D_13_1 := by
  intro M hM per hper lo L s d φ k₀ hL hd hds
  have hp : (0 : ℝ) < per := by exact_mod_cast hper
  have hM' : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  -- first interior plane
  set y := lo + d + (L - M * d) / 2 with hy
  set k := ⌊(y - φ) / per⌋ with hk
  have hk1 : φ + k * per ≤ y := by
    have := Int.floor_le ((y - φ) / per); rw [le_div_iff₀ hp] at this; linarith
  have hk2 : y - per < φ + k * per := by
    have := Int.lt_floor_add_one ((y - φ) / per); rw [div_lt_iff₀ hp] at this; rw [hk]; nlinarith
  obtain ⟨e, he⟩ := hd
  set z := φ + k * per with hz
  have hdev : |L - M * d| ≤ k₀ + M * per / 2 := by
    have h1 : |s - M * d| ≤ M * per / 2 := by
      have : s - M * d = -(M * (d - s / M)) := by field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hM0]; nlinarith
    calc |L - M * d| = |(L - s) + (s - M * d)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  obtain ⟨g1, g2⟩ := abs_le.1 hdev
  have hk0 : 0 ≤ k₀ := (abs_nonneg _).trans hL
  refine ⟨fun i => if i = 0 then lo else if i < M then z + (i - 1) * d else lo + L, by simp, by simp [show M ≠ 0 by omega],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    simp only [show i + 1 ≠ 0 by omega, show i ≠ 0 by omega, h2, show i < M by omega, if_true, if_false]
    push_cast; ring
  · intro i h1 h2
    simp only [show i ≠ 0 by omega, h2, if_true, if_false]
    exact ⟨k + (i - 1) * e, by rw [he, hz]; push_cast; ring⟩
  · simp only [show 1 < M by omega, if_true, one_ne_zero, if_false]
    push_cast
    rw [abs_le]; constructor <;> nlinarith
  · simp only [show M ≠ 0 by omega, show M - 1 ≠ 0 by omega, show M - 1 < M by omega, lt_irrefl, if_true, if_false]
    rw [Nat.cast_sub (by omega)]; push_cast
    rw [abs_le]; constructor <;> nlinarith
  · intro i hi
    have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have hpos : 0 ≤ k₀ / 2 + per * ((M : ℝ) / 4 + 1) := by positivity
    by_cases h0 : i = 0
    · subst h0; simpa using hpos
    by_cases h1 : i < M
    · simp only [h0, h1, if_true, if_false]
      have e1 : z + (i - 1) * d - (lo + i * L / M) = (z - y) + (1 / 2 - i / M) * (L - M * d) := by
        rw [hy]; field_simp; ring
      have e2 : |(1 / 2 - (i : ℝ) / M)| ≤ 1 / 2 := by
        have a1 : (i : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact hi'
        have a2 : 0 ≤ (i : ℝ) / M := by positivity
        rw [abs_le]; constructor <;> linarith
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have e3 : |z - y| ≤ per := by rw [abs_le]; constructor <;> linarith
      have e4 : |1 / 2 - (i : ℝ) / M| * |L - M * d| ≤ 1 / 2 * (k₀ + M * per / 2) := by gcongr
      nlinarith
    · have : i = M := by omega
      subst this
      simp only [h0, lt_irrefl, if_false]
      have : lo + L - (lo + i * L / i) = 0 := by field_simp; ring
      rw [this, abs_zero]; exact hpos
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨f, hf⟩ i hi
    by_cases h0 : i = 0
    · exact ⟨a, by simp [h0, ha]⟩
    by_cases h1 : i < M
    · exact ⟨f + k * per + (i - 1) * (e * per), by simp only [h0, h1, if_true, if_false]; rw [hz, hf, he]; push_cast; ring⟩
    · exact ⟨a + b, by simp only [h0, h1, if_false]; rw [ha, hb]; push_cast; ring⟩

/-- the constant of the text, `C_mesh = k₀ + c_P(M_g+1)`, covers the distance to the true dyadic planes for `M_g = 2^J`: these
differ from `lo + iL/M` by at most `J/2` grains (half a grain per level, `Fin.plane_ideal`; NOT a bounded number of grains). -/
theorem Cmesh_ok (J : ℕ) (k₀ cP : ℝ) (hk : 0 ≤ k₀) (hc : (b₀ : ℝ) ≤ cP) :
    k₀ / 2 + cP * ((2 : ℝ) ^ J / 4 + 1) + b₀ * (J / 2) ≤ k₀ + cP * ((2 : ℝ) ^ J + 1) := by
  have h1 : (J : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self (n := J))
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  have hJ : (0 : ℝ) ≤ J := by positivity
  have h2 : (b₀ : ℝ) * (J / 2) ≤ cP * (J / 2) := by gcongr
  have h3 : cP * (J / 2) ≤ cP * (3 / 4 * 2 ^ J) := by
    refine mul_le_mul_of_nonneg_left ?_ (hb.le.trans hc); linarith
  nlinarith

/-- `k₀ = 2c_P(M_g+1) + 4𝖡 + 4c_P` (line 3376): the outer cubes of D.13.1 are in the class -/
theorem k0_choice (M : ℕ) (cP B k : ℝ) (hB : 0 ≤ B) (hc : 0 ≤ cP) (hk : k = 2 * cP * (M + 1) + 4 * B + 4 * cP) :
    4 * B + 4 * cP ≤ k ∧ k / 2 + cP * (M + 1) ≤ k := by
  have : (0 : ℝ) ≤ M := by positivity
  constructor <;> nlinarith [mul_nonneg hc this]

/-- **D.13.2** (line 3303) in one direction for a spatial axis: planes of level `j` of a box whose length differs from `s` by at
most `κ`, moved by at most `c_P`; the cell has length within `κ/2^j + 2c_P + b₀` of `s/2^j` (the text: `κ/2^j + 4c_P`). -/
theorem D_13_2_proof (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) (s κ cP : ℝ)
    (hs : |(L : ℝ) - s| ≤ κ) (hcP : (b₀ : ℝ) ≤ cP) (j k : ℕ) (hk : k < 2 ^ j) (x x' : ℝ)
    (hx : |x - xplane o up lo (lo + L) j k| ≤ cP) (hx' : |x' - xplane o up lo (lo + L) j (k + 1)| ≤ cP) :
    |(x' - x) - s / 2 ^ j| ≤ κ / 2 ^ j + 4 * cP := by
  have h := Fin.tile_width o up lo L h1 h2 s κ hs j k hk
  have hb : (b₀ : ℝ) = 256 := by norm_num [b₀]
  push_cast at h
  rw [abs_lt] at h
  rw [abs_le] at hx hx' ⊢
  constructor <;> linarith [h.1, h.2, hx.1, hx.2, hx'.1, hx'.2]

/-- and it is in the class for `s/2^j ≥ 16k₀`, `j ≥ 1` () -/
theorem D_13_2_class {P : Params} (hd : D1 P c) (s : ℝ) (j : ℕ) (hj : 1 ≤ j) (hs : 16 * c.k₀ ≤ s / 2 ^ j) :
    Kn c s / 2 ^ j + 4 * c.cP ≤ c.k₀ / 2 + 4 * c.cP ∧ c.k₀ / 2 + 4 * c.cP ≤ Kn c (s / 2 ^ j) := by
  have hcP : (0 : ℝ) < c.cP := lt_of_lt_of_le (by norm_num [b₀]) hd.cPb
  have hk : 10 * c.cP ≤ c.k₀ := by linarith [hd.k0, hd.BcP]
  have h2 : (2 : ℝ) ≤ 2 ^ j := by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hj
  constructor
  · have : Kn c s / 2 ^ j ≤ c.k₀ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : Kn c s ≤ c.k₀ := min_le_left _ _
      nlinarith
    linarith
  · exact le_min (by linarith) (by linarith)

/-- **D.13.4 (faces with data on another grid)**, line 3305, for one face. `W, lam` carries (R1) on face `f` with anchor `v`;
`Q', lam'` is a box whose face `f` is a part of it (same actions, same letters). Both forms of the text: a constant anchor, and
anchors `u T` per tile of a level `k` (then only `|F_P| ≤ C a r²+…`). `|P|_ref` is replaced by `r²`, to which it is equal up to
the error term. The displacement `C_m` of the two grids enters through the hypothesis on `Q'` that its own planes at levels `≤ k'`
are within `C_m` of planes of `W`'s elementary grid; as the text says "a square in any position", this is not needed and is dropped. -/
def D_13_4 : Prop := ∀ Cm : ℝ, ∃ C : ℝ, ∀ (S : State), SOk P₀ c S → ∀ (W Q' : Box) (lam lam' : Record) (f : Face)
  (v a : ℝ), Near c W → Near c Q' → (S.P.B : ℝ) ≤ Q'.s → Q'.s ≤ W.s → WellFormed W lam → WellFormed Q' lam' →
  0 ≤ a → a ≤ S.P.h₀ / 4 → |v| ≤ a →
  (f.temporal = false → ∀ T ∈ tilesAt (lastLevel S.P.B W.s), T.f = f → StdLateral Pal W lam T) →
  (f.temporal = true → ∀ T ∈ tilesAt (lastLevel S.P.B W.s), T.f = f →
    StdTemporal Pal W (if f = .tlo then lam.wlo else lam.whi) T) →
  (∀ T ∈ allTiles S.P.B Q', T.f = f → T.region Q' ⊆ (⟨f, 0, 0, 0⟩ : Tile).region W ∧
    onTile Q' lam' T = lam.acts.filter (fun b => decide (b.f = f) && @decide (b.foot ∈ T.region Q') (Classical.dec _))) →
  (∀ x ∈ Q'.sites, x ∈ W.sites ∧ (f = .tlo → lam'.wlo x = lam.wlo x) ∧ (f = .thi → lam'.whi x = lam.whi x)) →
  ((∀ T ∈ allTiles S.P.B W, T.f = f → |flux S.P W lam T - v * T.width W ^ 2| ≤ 4) →
    ∀ T ∈ allTiles S.P.B Q', T.f = f → |flux S.P Q' lam' T - v * T.width Q' ^ 2| ≤
      C * (1 + T.width Q' * Real.log (2 + T.width Q'))) ∧
  (∀ (k : ℕ) (u : Tile → ℝ), k ≤ lastLevel S.P.B W.s → W.s / 2 ^ k ≥ Q'.s / Cm → (∀ T, |u T| ≤ a) →
    (∀ T ∈ tilesAt k, T.f = f → ∀ T' ∈ allTiles S.P.B W, T'.f = f → k ≤ T'.j → T'.region W ⊆ T.region W →
      |flux S.P W lam T' - u T * T'.width W ^ 2| ≤ 4) →
    ∀ T ∈ allTiles S.P.B Q', T.f = f → |flux S.P Q' lam' T| ≤
      C * a * T.width Q' ^ 2 + C * (1 + T.width Q' * Real.log (2 + T.width Q')))

/-- **D.13.5, the measure of the excluded phases** (line 3306): `n` planes `α i + β i θ` with speed `|β i| ≥ c₀/s` and `m`
inherited clocks; the phases in `[0, per)` for which some plane is within `δ` of a clock have measure at most `n·m·2δs/c₀`. -/
theorem D_13_5_measure (n m : ℕ) (α β : Fin n → ℝ) (t : Fin m → ℝ) (c₀ s δ : ℝ) (hc : 0 < c₀) (hs : 0 < s) (hδ : 0 ≤ δ)
    (hβ : ∀ i, c₀ / s ≤ |β i|) :
    volume {θ : ℝ | ∃ i j, |α i + β i * θ - t j| < δ} ≤ ENNReal.ofReal ((n : ℝ) * m * (2 * δ * s / c₀)) := by
  have h1 : ∀ i j, volume {θ : ℝ | |α i + β i * θ - t j| < δ} ≤ ENNReal.ofReal (2 * δ * s / c₀) := by
    intro i j
    have hb : 0 < |β i| := lt_of_lt_of_le (by positivity) (hβ i)
    have hb0 : β i ≠ 0 := abs_pos.1 hb
    have : {θ : ℝ | |α i + β i * θ - t j| < δ} ⊆ Metric.ball ((t j - α i) / β i) (δ / |β i|) := by
      intro θ hθ
      rw [Set.mem_setOf_eq] at hθ
      rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hb, ← abs_mul]
      have : (θ - (t j - α i) / β i) * β i = α i + β i * θ - t j := by field_simp; ring
      rwa [this]
    refine (measure_mono this).trans ?_
    rw [Real.volume_ball]
    refine ENNReal.ofReal_le_ofReal ?_
    have : δ / |β i| ≤ δ * s / c₀ := by
      calc δ / |β i| ≤ δ / (c₀ / s) := by gcongr; exact hβ i
        _ = _ := by field_simp
    calc 2 * (δ / |β i|) ≤ 2 * (δ * s / c₀) := by linarith
      _ = _ := by ring
  have e : {θ : ℝ | ∃ i j, |α i + β i * θ - t j| < δ} = ⋃ q : Fin n × Fin m, {θ : ℝ | |α q.1 + β q.1 * θ - t q.2| < δ} := by
    ext θ; simp
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => h1 q.1 q.2).trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) * m)]
  refine le_of_eq ?_
  congr 1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]; push_cast; ring

#print axioms D_13_1_proof
#print axioms Cmesh_ok
#print axioms D_13_2_proof
#print axioms D_13_2_class
#print axioms D_13_5_measure
end FH
