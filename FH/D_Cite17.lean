/-
FH.D_Cite17: applications inside the proof of Theorem D.17 (lines 3440-3464) with their hypotheses discharged:
* `D17_exposed`: Lemma D.17″ for an interior cell. The cell has nominal side `2^{-j}D`, the lemma speaks of `d_j`
  (`2^{-j}D` rounded down); the mismatch is repaired here by `Regular.rescale` and `lastLevel_dj`.
* `D17_raw_hyps`: every hypothesis of Lemma D.8′ on the root record, for the class `𝒜(A₅)` (tolerance `2h₀`, factor 2).
* `visited_sum`: the visited sum is at most `A₅ 2^{-σj} T`.
* `terminals_small`: the terminal cost of `raw_cell` is `o(T)`.
-/
import FH.D_CiteRaw
import FH.D_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}

/-! ## Change of the nominal side -/
def Box.withSide (Q : Box) (s : ℝ) : Box := { Q with s := s }

theorem dj_le {R : ℝ} {j : ℕ} (h : (b₀ : ℝ) ≤ R / 2 ^ j) : dj R j ≤ R / 2 ^ j ∧ R / 2 ^ j < dj R j + b₀ ∧ (b₀ : ℝ) ≤ dj R j := by
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  have h1 : (1 : ℝ) ≤ R / 2 ^ j / b₀ := by rw [le_div_iff₀ hb]; linarith
  have h2 : 1 ≤ dIdx R j := Nat.le_floor (by simpa using h1)
  have h3 : (1 : ℝ) ≤ dIdx R j := by exact_mod_cast h2
  have e : dj R j = b₀ * dIdx R j := by
    simp only [dj, Qj, cubeBox]
    rw [max_eq_left h2]
  have h4 : (dIdx R j : ℝ) ≤ R / 2 ^ j / b₀ := Nat.floor_le (by linarith)
  have h5 : R / 2 ^ j / b₀ < dIdx R j + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hb] at h4
  rw [div_lt_iff₀ hb] at h5
  rw [e]
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- rounding the side down to a multiple of `b₀` does not change the last level, because `b₀ ∣ 𝖡` -/
theorem lastLevel_dj {B : ℕ} (hB : 0 < B) (hbB : b₀ ∣ B) {R : ℝ} {j : ℕ} (h : (b₀ : ℝ) ≤ R / 2 ^ j) :
    lastLevel B (dj R j) = lastLevel B (R / 2 ^ j) := by
  obtain ⟨h1, h2, h3⟩ := dj_le h
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  unfold lastLevel
  congr 1
  refine le_antisymm (Nat.floor_le_floor (by gcongr)) ?_
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hB']
  obtain ⟨q, hq⟩ := hbB
  have h4 : ((⌊R / 2 ^ j / B⌋₊ : ℕ) : ℝ) * B ≤ R / 2 ^ j := by
    rw [← le_div_iff₀ hB']; exact Nat.floor_le (by have : 0 ≤ R / 2 ^ j := by linarith
                                                   positivity)
  -- both sides are multiples of `b₀`
  have e1 : ((⌊R / 2 ^ j / B⌋₊ : ℕ) : ℝ) * B = b₀ * ((⌊R / 2 ^ j / B⌋₊ * q : ℕ) : ℝ) := by rw [hq]; push_cast; ring
  have h6 : ⌊R / 2 ^ j / B⌋₊ * q ≤ dIdx R j := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hb]; rw [e1] at h4; linarith
  rw [e1]
  have h7 : ((⌊R / 2 ^ j / B⌋₊ * q : ℕ) : ℝ) ≤ dIdx R j := by exact_mod_cast h6
  calc (b₀ : ℝ) * ((⌊R / 2 ^ j / B⌋₊ * q : ℕ) : ℝ) ≤ b₀ * dIdx R j := by gcongr
    _ ≤ dj R j := by
        simp only [dj, Qj, cubeBox]
        have : ((dIdx R j : ℕ) : ℝ) ≤ ((max (dIdx R j) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
        gcongr

/-- regular data for one nominal side are regular data for another one with the same last level, with rescaled anchors -/
theorem Regular.rescale {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ} (h : Regular Pal P Q lam v) {s : ℝ}
    (hs : 0 < s) (hl : lastLevel P.B s = lastLevel P.B Q.s) :
    Regular Pal P (Q.withSide s) lam (fun f => v f * (Q.s / s) ^ 2) := by
  refine ⟨h.wf, h.half, fun f => ⟨fun hf T hT hTf => (h.face f).lat hf T (hl ▸ hT) hTf,
    fun hf T hT hTf => (h.face f).tem hf T (hl ▸ hT) hTf, fun T hT hTf => ?_⟩, h.site, h.net, h.par⟩
  have hT' : T ∈ allTiles P.B Q := by
    have e : allTiles P.B (Q.withSide s) = allTiles P.B Q := by
      unfold allTiles; rw [show lastLevel P.B (Q.withSide s).s = lastLevel P.B Q.s from hl]
    rwa [e] at hT
  have := (h.face f).r1 T hT' hTf
  have e : v f * (Q.s / s) ^ 2 * T.width (Q.withSide s) ^ 2 = v f * T.width Q ^ 2 := by
    unfold Tile.width Box.withSide; field_simp
  rw [e]; exact this

theorem abs_dot_le (f : Face) (v : V3_D) : |f.dot v| ≤ Real.sqrt (V3_D.sq v) := by
  have h : ∀ i, |v i| ≤ Real.sqrt (V3_D.sq v) := fun i => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  cases f <;> simp only [Face.dot, abs_neg] <;> exact h _

/-- **(L4) for a cell of the grid of D.17.** Hypotheses on the cell: nominal side `2^{-j}D`; perturbation at most
`k₀/2 + 4c_P` (Lemma D.13.2); period-compatible; regular data with anchors within `(ε'/2)a` of `a v_k·ν`. The two
constants needed are `k₀ ≥ 10 c_P` (true: `k₀ ≥ 4𝖡 + 4c_P`, `𝖡 ≥ 32c_P`) and `D` large. -/
theorem D17_exposed (h17 : D_17'' A P₀ c Pal) : ∀ Mv > 0, ∀ ε₁ > 0, ∃ ε' > 0, ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ)
    (q : V3_D → ℝ), Density R qj q → ∀ (N : ℕ) (z v : Fin N → V3_D),
    (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) →
    ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop, ∀ (k : Fin N) (Q : Box) (lam : Record) (u : Face → ℝ) (ext : Ext),
      Q.IsNearCube (c.k₀ / 2 + 4 * c.cP) → Q.s = R.D n / 2 ^ j → PerCompat Q → ext.fits Q lam →
      Regular Pal (R.S n).P Q lam u →
      (∀ f, |u f - aR (R.S n).P (R.D n) * f.dot (v k)| ≤ ε' / 2 * aR (R.S n).P (R.D n)) →
      lower ((R.S n).P.p * Q.vol - aR (R.S n).P (R.D n) ^ 2 * Q.vol * (qstar q (v k) + ε₁)) (Zfree (R.S n) 0 ext Q lam) := by
  intro Mv hMv ε₁ hε₁
  obtain ⟨ε', hε', h⟩ := h17 Mv hMv ε₁ hε₁
  refine ⟨ε', hε', fun R qj q hq N z v hz => ?_⟩
  obtain ⟨j₁, h⟩ := h R qj q hq N z v hz
  refine ⟨j₁, fun j hj => ?_⟩
  have hdiv : Tendsto (fun n => R.D n / 2 ^ j) atTop atTop := R.top.atTop_div_const (by positivity)
  have hd := (R.ok 0).d1
  have hb : (0 : ℝ) < b₀ := by norm_num [b₀]
  filter_upwards [h j hj, hdiv.eventually_ge_atTop (16 * c.k₀ + 2 * b₀),
    hdiv.eventually_ge_atTop (2 * b₀ + 12 * b₀ * (Mv + ε') / ε')] with n hn h1 h2 k Q lam u ext hQ hs hper hfit hreg hu
  have hBp : 0 < (R.S n).P.B := by
    obtain ⟨i, hi⟩ := (R.ok n).d1.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hbB : b₀ ∣ (R.S n).P.B := by obtain ⟨i, hi⟩ := (R.ok n).d1.Bdy; exact ⟨_, hi⟩
  have hk0 : 10 * c.cP ≤ c.k₀ := by linarith [hd.k0, hd.BcP, hd.cPb]
  have hcP : (b₀ : ℝ) ≤ c.cP := hd.cPb
  have hbs : (b₀ : ℝ) ≤ R.D n / 2 ^ j := by linarith
  obtain ⟨g1, g2, g3⟩ := dj_le hbs
  set d := dj (R.D n) j with hddef
  have hd0 : 0 < d := by linarith
  have hl : lastLevel (R.S n).P.B d = lastLevel (R.S n).P.B Q.s := by rw [hs]; exact lastLevel_dj hBp hbB hbs
  have hratio : (Q.s / d) ^ 2 - 1 ≤ 3 * b₀ / d ∧ 0 ≤ (Q.s / d) ^ 2 - 1 := by
    rw [hs]
    have e : R.D n / 2 ^ j / d = 1 + (R.D n / 2 ^ j - d) / d := by field_simp; ring
    have y0 : 0 ≤ (R.D n / 2 ^ j - d) / d := div_nonneg (by linarith) hd0.le
    have y1 : (R.D n / 2 ^ j - d) / d ≤ b₀ / d := by gcongr; linarith
    have y2 : (b₀ : ℝ) / d ≤ 1 := by rw [div_le_one hd0]; exact g3
    rw [e]
    have : 3 * (b₀ : ℝ) / d = 3 * (b₀ / d) := by ring
    rw [this]
    constructor <;> nlinarith
  have ha : 0 < aR (R.S n).P (R.D n) := by
    have : 0 < R.D n := by linarith [R.one n]
    unfold aR; positivity
  have key := hn k (Q.withSide d) lam (fun f => u f * (Q.s / d) ^ 2) ext ?_ rfl hper ?_ (hreg.rescale hd0 hl) ?_
  · exact key
  · obtain ⟨q1, q2, q3, q4⟩ := hQ
    have hK : c.k₀ / 2 + 4 * c.cP + b₀ ≤ Kn c d := by
      unfold Kn
      refine le_min (by linarith) (by linarith)
    have hsd : |Q.s - d| ≤ b₀ := by rw [hs, abs_of_nonneg (by linarith)]; linarith
    show Q.OnLattice ∧ |(Q.L1 : ℝ) - d| ≤ Kn c d ∧ |(Q.L2 : ℝ) - d| ≤ Kn c d ∧ |Q.len - d| ≤ Kn c d
    refine ⟨q1, ?_, ?_, ?_⟩
    · exact (abs_sub_le _ Q.s _).trans (by linarith)
    · exact (abs_sub_le _ Q.s _).trans (by linarith)
    · exact (abs_sub_le _ Q.s _).trans (by linarith)
  · cases ext with
    | open_ => trivial
    | cond h => exact ⟨hfit.out, hfit.lo⟩
  · intro f
    set a := aR (R.S n).P (R.D n)
    have hv : |f.dot (v k)| ≤ Mv := (abs_dot_le f _).trans (hz k).2
    have hu1 : |u f| ≤ (Mv + ε') * a := by
      have := abs_sub_abs_le_abs_sub (u f) (a * f.dot (v k))
      rw [abs_mul, abs_of_pos ha] at this
      have := hu f
      nlinarith
    have e : u f * (Q.s / d) ^ 2 - a * f.dot (v k) = (u f - a * f.dot (v k)) + u f * ((Q.s / d) ^ 2 - 1) := by ring
    show |u f * (Q.s / d) ^ 2 - a * f.dot (v k)| ≤ ε' * a
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hratio.2]
    have h3 : 3 * b₀ / d * (Mv + ε') ≤ ε' / 2 := by
      have h4 : 12 * b₀ * (Mv + ε') / ε' ≤ 2 * d := by linarith
      rw [div_le_iff₀ hε'] at h4
      rw [div_mul_eq_mul_div, div_le_iff₀ hd0]; linarith
    calc |u f - a * f.dot (v k)| + |u f| * ((Q.s / d) ^ 2 - 1) ≤ ε' / 2 * a + (Mv + ε') * a * (3 * b₀ / d) := by
          gcongr
          · exact hu f
          · exact hratio.2
          · exact hratio.1
      _ = ε' / 2 * a + 3 * b₀ / d * (Mv + ε') * a := by ring
      _ ≤ ε' / 2 * a + ε' / 2 * a := by gcongr
      _ = ε' * a := by ring

/-! ## The root record of the first layer -/

theorem flux_of_raw {P : Params} {Q W : Box} {lam lamW : Record} {T T' : Tile} (hf : T'.f = T.f)
    (ho : onTile Q lam T' = onTile W lamW T) (hs : T.f.temporal = true → T'.sites Q = T.sites W)
    (hw : ∀ x ∈ T.sites W, (T.f = .tlo → lam.wlo x = lamW.wlo x) ∧ (T.f = .thi → lam.whi x = lamW.whi x)) :
    flux P Q lam T' = flux P W lamW T ∧ (T.f = .tlo → NP Q lam.wlo T' = NP W lamW.wlo T) ∧ (T.f = .thi → NP Q lam.whi T' = NP W lamW.whi T) := by
  have h1 : T.f = .tlo → NP Q lam.wlo T' = NP W lamW.wlo T := fun h => by
    unfold NP count; rw [hs (by rw [h]; rfl)]; exact Finset.sum_congr rfl fun x hx => by rw [(hw x hx).1 h]
  have h2 : T.f = .thi → NP Q lam.whi T' = NP W lamW.whi T := fun h => by
    unfold NP count; rw [hs (by rw [h]; rfl)]; exact Finset.sum_congr rfl fun x hx => by rw [(hw x hx).2 h]
  refine ⟨?_, h1, h2⟩
  unfold flux
  rw [hf, ho]
  rcases h : T.f with _ | _ | _ | _ | _ | _ <;> dsimp only
  · rw [h1 h, hs (by rw [h]; rfl)]
  · rw [h2 h, hs (by rw [h]; rfl)]

theorem mobile_congr {R : Finset Site} {w w' : Word} (h : ∀ x ∈ R, w x = w' x) : Mobile R w → Mobile R w' := by
  rintro (⟨x, hx, h1⟩ | ⟨x, hx, y, hy, h1, h2, h3⟩)
  · exact Or.inl ⟨x, hx, by rw [← h x hx]; exact h1⟩
  · exact Or.inr ⟨x, hx, y, hy, h1, by rw [← h x hx]; exact h2, by rw [← h x hx, ← h y hy]; exact h3⟩

/-- a raw tile of the cell is bad iff the tile of the root record is -/
theorem bad_of_raw {P : Params} {h : ℝ} {Q W : Box} {lam lamW : Record} {T T' : Tile} (hf : T'.f = T.f)
    (hwd : T'.width Q = T.width W) (ho : onTile Q lam T' = onTile W lamW T) (hs : T.f.temporal = true → T'.sites Q = T.sites W)
    (hw : ∀ x ∈ T.sites W, (T.f = .tlo → lam.wlo x = lamW.wlo x) ∧ (T.f = .thi → lam.whi x = lamW.whi x)) :
    Bad P h W lamW T → Bad P h Q lam T' := by
  obtain ⟨e1, e2, e3⟩ := flux_of_raw (P := P) hf ho hs hw
  unfold Bad
  rw [hf, hwd, ho, e1]
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht, if_pos ht, hs ht]
    by_cases h2 : T.f = .tlo
    · simp only [h2, if_true, e2 h2]
      exact Or.imp_right (Or.imp_right fun hm hm' => hm (mobile_congr (fun x hx => (hw x hx).1 h2) hm'))
    · have h3 : T.f = .thi := by revert ht h2; cases T.f <;> simp [Face.temporal]
      simp only [h2, if_false, e3 h3]
      exact Or.imp_right (Or.imp_right fun hm hm' => hm (mobile_congr (fun x hx => (hw x hx).2 h3) hm'))
  · rw [if_neg ht, if_neg ht]; exact id
theorem bad_iff_raw {P : Params} {h : ℝ} {Q W : Box} {lam lamW : Record} {T T' : Tile} (hf : T'.f = T.f)
    (hwd : T'.width Q = T.width W) (ho : onTile Q lam T' = onTile W lamW T) (hs : T.f.temporal = true → T'.sites Q = T.sites W)
    (hw : ∀ x ∈ T.sites W, (T.f = .tlo → lam.wlo x = lamW.wlo x) ∧ (T.f = .thi → lam.whi x = lamW.whi x)) :
    Bad P h W lamW T ↔ Bad P h Q lam T' := by
  refine ⟨bad_of_raw hf hwd ho hs hw, ?_⟩
  by_cases ht : T.f.temporal = true
  · refine bad_of_raw hf.symm hwd.symm ho.symm (fun _ => (hs ht).symm) fun x hx => ?_
    rw [hf]; obtain ⟨q1, q2⟩ := hw x (hs ht ▸ hx); exact ⟨fun h => (q1 h).symm, fun h => (q2 h).symm⟩
  · unfold Bad; rw [hf, hwd, ho, if_neg ht, if_neg ht]; exact id

/-- All hypotheses of Lemma D.8′ on the root record, for a record of the class `𝒜(A₅)` and a first-layer cell `W`
whose raw tiles are tiles of the record: tolerance `2h₀`, factor 2, `ζ₀ = ζ`, `E = 2D^{-10σ}T`, `T_test = T`. -/
theorem D17_raw_hyps {P : Params} (he : ExpOk P) {A₅ Csep : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face}
    (hA : ClassA P A₅ Csep Q lam) (hD : 1 ≤ Q.s) (hraw : RawFrom P.B Q lam W lamW I)
    (hadd : ∀ a ∈ lamW.added, a ∈ lam.added) (hWs : Q.s ^ P.ζ ≤ W.s) :
    let T := TT P ⊤ Q.s
    0 < T ∧ RootTests P 2 (2 * P.C₀) P.ζ (2 * Q.s ^ (-10 * P.σ) * T) T Q lam ∧ CondQ P Q lam ∧
    (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) ∧
    (∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P (2 * P.h₀) W lamW T → T.width W ≤ Q.s ^ P.ζ) ∧
    (∀ T ∈ tilesAt 0, T.f ∈ I → ¬ Bad P (2 * P.h₀) W lamW T) := by
  have hD0 : 0 < Q.s := by linarith
  have hscr : ¬ Screened P ⊤ Q.s := by unfold Screened; rw [top_le_iff]; exact ENNReal.ofReal_ne_top
  obtain ⟨hwf, ⟨t1, t2, t3, t4, t5⟩, hadded⟩ := hA
  obtain ⟨t5, t6, t7⟩ := t5 hscr
  have hbad : ∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P (2 * P.h₀) W lamW T → T.width W < Q.s ^ P.ζ := by
    intro T hT hTI hb
    obtain ⟨T', hT', e1, -, e3, e4, e5, e6⟩ := hraw T hT hTI
    have := t6.1 T' hT' (bad_of_raw e1 e3 e4 e5 e6 hb)
    rwa [e3] at this
  refine ⟨?_, ⟨t2, t3, ?_, t7⟩, hadded.condQ, fun a ha t ht => hadded.sepClock a (hadd a ha) t ht,
    fun T hT hTI hb => (hbad T hT hTI hb).le, fun T hT hTI hb => ?_⟩
  · unfold TT; rw [amp_top P he.p1pos _ hD0]; positivity
  · unfold test4 at t4
    rw [if_neg hscr] at t4
    refine t4.trans (le_of_eq ?_)
    show 2 * _ = _
    ring
  · have hT' : T ∈ allTiles P.B W := Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩
    have := hbad T hT' hTI hb
    unfold Tile.width at this
    rw [(mem_tilesAt_D.1 hT).1, pow_zero, div_one] at this
    linarith

/-- line 3456: for good tiles of level at least `j` the visited sum is at most `A₅ 2^{-σj} T`. -/
theorem visited_sum {P : Params} {c : DConst} (he : ExpOk P) (hd : D1 P c) {A₅ Csep : ℝ} {Q : Box} {lam : Record}
    (hA : ClassA P A₅ Csep Q lam) (hB : (P.B : ℝ) ≤ Q.s) (j : ℕ) (V : Finset Tile) (hV : V ⊆ allTiles P.B Q)
    (hj : ∀ T ∈ V, j ≤ T.j ∧ |flux P Q lam T| ≤ 2 * P.h₀ * T.width Q ^ 2) :
    ∑ T ∈ V, flux P Q lam T ^ 2 / T.width Q ≤ A₅ * (2 : ℝ) ^ (-(P.σ * j)) * TT P ⊤ Q.s := by
  have hB1 : 1 ≤ P.B := by
    obtain ⟨i, hi⟩ := hd.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hBR : (1 : ℝ) ≤ P.B := by exact_mod_cast hB1
  have hD0 : 0 < Q.s := by linarith
  have hscr : ¬ Screened P ⊤ Q.s := by unfold Screened; rw [top_le_iff]; exact ENNReal.ofReal_ne_top
  have h5 := (hA.tests.2.2.2.2 hscr).1
  have hT0 : 0 < TT P ⊤ Q.s := by unfold TT; rw [amp_top P he.p1pos _ hD0]; positivity
  unfold test5 at h5
  rw [div_le_iff₀ hT0] at h5
  have e5 : (tolD17 P A₅).A5 = A₅ := rfl
  rw [e5] at h5
  have hw : ∀ T ∈ allTiles P.B Q, 0 < T.width Q := fun T hT => by linarith [width_ge (by omega) hB hT]
  have hsub := (Finset.sum_le_sum_of_subset_of_nonneg hV (f := fun T => (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
    hfun (flux P Q lam T / T.width Q ^ 2)) (fun T hT _ => by
      have := hw T hT
      have := hfun_nonneg (flux P Q lam T / T.width Q ^ 2)
      positivity)).trans h5
  have hp : (0 : ℝ) < 2 ^ (-(P.σ * j)) := by positivity
  have : ∑ T ∈ V, flux P Q lam T ^ 2 / T.width Q ≤ (2 : ℝ) ^ (-(P.σ * j)) *
      ∑ T ∈ V, (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have hr := hw T (hV hT)
    obtain ⟨h1, h2⟩ := hj T hT
    have h3 : |flux P Q lam T / T.width Q ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < T.width Q ^ 2), div_le_one (by positivity)]
      have := hd.h0le
      nlinarith [sq_nonneg (T.width Q)]
    have e : Q.s / T.width Q = 2 ^ T.j := by unfold Tile.width; field_simp
    rw [hfun_small h3, e]
    have h4 : (2 : ℝ) ^ (P.σ * j) ≤ ((2 : ℝ) ^ T.j) ^ P.σ := by
      rw [← Real.rpow_natCast 2 T.j, ← Real.rpow_mul (by norm_num), mul_comm]
      have : (j : ℝ) ≤ T.j := by exact_mod_cast h1
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right this he.σpos.le)
    have e2 : T.width Q ^ 3 * (flux P Q lam T / T.width Q ^ 2) ^ 2 = flux P Q lam T ^ 2 / T.width Q := by field_simp
    have h6 : 1 ≤ (2 : ℝ) ^ (-(P.σ * j)) * ((2 : ℝ) ^ T.j) ^ P.σ := by
      calc (1 : ℝ) = 2 ^ (-(P.σ * j)) * 2 ^ (P.σ * j) := by rw [← Real.rpow_add (by norm_num)]; simp
        _ ≤ _ := by gcongr
    have h7 : 0 ≤ flux P Q lam T ^ 2 / T.width Q := by positivity
    calc flux P Q lam T ^ 2 / T.width Q ≤ (2 ^ (-(P.σ * j)) * ((2 : ℝ) ^ T.j) ^ P.σ) * (flux P Q lam T ^ 2 / T.width Q) := by nlinarith
      _ = _ := by rw [← e2]; ring
  refine this.trans ?_
  calc _ ≤ (2 : ℝ) ^ (-(P.σ * j)) * (A₅ * TT P ⊤ Q.s) := by gcongr
    _ = _ := by ring

/-- `D^x ≤ ε D^y` for large `D` if `x < y` -/
theorem rpow_small (R : Run A P₀ c) {x y : ℝ} (h : x < y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, R.D n ^ x ≤ ε * R.D n ^ y := by
  have h1 := ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp R.top).eventually_le_const hε
  filter_upwards [h1] with n hn
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have e : R.D n ^ x = R.D n ^ (-(y - x)) * R.D n ^ y := by rw [← Real.rpow_add hD0]; congr 1; ring
  rw [e]
  simp only [Function.comp] at hn
  gcongr

/-- **Terminal costs are `o(T)`** (line 3456, the "three inequalities"): the last term of `raw_cell` with
`∑_bad r³ ≤ 2D^{-10σ}T`, `E = 2D^{-10σ}T`, `T_test = T = D^{3-2γ}`, `ζ₀ = ζ`. Uses only `ExpOk`. -/
theorem terminals_small (R : Run A P₀ c) (rs : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ bv : ℝ, 0 ≤ bv →
    let D := R.D n; let T := D ^ (3 - 2 * P₀.γ)
    bv ≤ 2 * D ^ (-10 * P₀.σ) * T →
    D ^ (4 * P₀.σ) * ((1 + D ^ (2 * P₀.σ)) * (D ^ 2 + bv) + 2 * D ^ (-10 * P₀.σ) * T) +
      (max rs (2 * D ^ P₀.ζ)) * D ^ P₀.σ * T / D + D ^ 2 * (1 + Real.log D) ≤ ε * T := by
  have he := R.exp
  have hσ := he.σpos
  have s1 := he.s1
  have s2 := he.s2
  have hζ : 0 < P₀.ζ := by linarith [he.s3]
  set δ := ε / 20 with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [rpow_small R (show 2 + 6 * P₀.σ < 3 - 2 * P₀.γ by linarith) hδ0,
    rpow_small R (show 6 * P₀.σ + (-10 * P₀.σ) + (3 - 2 * P₀.γ) < 3 - 2 * P₀.γ by linarith) hδ0,
    rpow_small R (show P₀.ζ + P₀.σ + (3 - 2 * P₀.γ) - 1 < 3 - 2 * P₀.γ by linarith) hδ0,
    (R.Dpow hζ).eventually_ge_atTop rs, log_small (g := 2 * P₀.γ) (by linarith) R 1 1 hδ0]
    with n h1 h2 h3 h4 h5 bv hbv0
  intro D T hbv
  have hD1 : 1 ≤ D := R.one n
  have hD0 : 0 < D := by linarith
  have hT0 : 0 < T := by positivity
  change D ^ (2 + 6 * P₀.σ) ≤ δ * T at h1
  have h2' : D ^ (6 * P₀.σ) * (D ^ (-10 * P₀.σ) * T) ≤ δ * T := by
    rw [← mul_assoc, ← Real.rpow_add hD0]; show D ^ _ * D ^ _ ≤ _; rw [← Real.rpow_add hD0]; exact h2
  have h3' : D ^ P₀.ζ * D ^ P₀.σ * T / D ≤ δ * T := by
    rw [← Real.rpow_add hD0]
    show D ^ _ * D ^ _ / D ≤ _
    rw [← Real.rpow_add hD0]
    nth_rewrite 2 [← Real.rpow_one D]
    rw [← Real.rpow_sub hD0]; exact h3
  have g1 : D ^ (4 * P₀.σ) * (1 + D ^ (2 * P₀.σ)) ≤ 2 * D ^ (6 * P₀.σ) := by
    have e : D ^ (6 * P₀.σ) = D ^ (4 * P₀.σ) * D ^ (2 * P₀.σ) := by rw [← Real.rpow_add hD0]; congr 1; ring
    have : 1 ≤ D ^ (2 * P₀.σ) := Real.one_le_rpow hD1 (by positivity)
    have : 0 ≤ D ^ (4 * P₀.σ) := by positivity
    rw [e]; nlinarith
  have g2 : D ^ (4 * P₀.σ) ≤ D ^ (6 * P₀.σ) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have e1 : D ^ (2 + 6 * P₀.σ) = D ^ (6 * P₀.σ) * D ^ 2 := by rw [add_comm, Real.rpow_add hD0, Real.rpow_two]
  rw [e1] at h1
  set p := D ^ (6 * P₀.σ)
  set r := D ^ (-10 * P₀.σ) * T with hr
  have hr0 : 0 ≤ r := by positivity
  have hp0 : 0 ≤ p := by positivity
  have b1 : D ^ (4 * P₀.σ) * ((1 + D ^ (2 * P₀.σ)) * (D ^ 2 + bv) + 2 * D ^ (-10 * P₀.σ) * T) ≤ 8 * (δ * T) := by
    have e : D ^ (4 * P₀.σ) * ((1 + D ^ (2 * P₀.σ)) * (D ^ 2 + bv) + 2 * D ^ (-10 * P₀.σ) * T) =
        D ^ (4 * P₀.σ) * (1 + D ^ (2 * P₀.σ)) * (D ^ 2 + bv) + 2 * (D ^ (4 * P₀.σ) * r) := by rw [hr]; ring
    rw [e]
    have hbv' : bv ≤ 2 * r := by rw [hr]; linarith
    calc _ ≤ 2 * p * (D ^ 2 + 2 * r) + 2 * (p * r) := by gcongr
      _ = 2 * (p * D ^ 2) + 6 * (p * r) := by ring
      _ ≤ _ := by linarith
  have b2 : (max rs (2 * D ^ P₀.ζ)) * D ^ P₀.σ * T / D ≤ 2 * (δ * T) := by
    have : max rs (2 * D ^ P₀.ζ) ≤ 2 * D ^ P₀.ζ := by
      have : 0 ≤ D ^ P₀.ζ := by positivity
      exact max_le (by linarith [show rs ≤ D ^ P₀.ζ from h4]) le_rfl
    calc _ ≤ 2 * D ^ P₀.ζ * D ^ P₀.σ * T / D := by gcongr
      _ = 2 * (D ^ P₀.ζ * D ^ P₀.σ * T / D) := by ring
      _ ≤ _ := by gcongr
  have b3 : D ^ 2 * (1 + Real.log D) ≤ δ * T := by
    have h6 : 1 + Real.log D ≤ δ * (D ^ (-(2 * P₀.γ)) * D) := by linarith [show 1 * Real.log D + 1 ≤ _ from h5]
    have h7 : D ^ (-(2 * P₀.γ)) * D * D ^ 2 = T := by
      show _ = D ^ _
      rw [show 3 - 2 * P₀.γ = -(2 * P₀.γ) + ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hD0, Real.rpow_natCast]; ring
    calc D ^ 2 * (1 + Real.log D) ≤ D ^ 2 * (δ * (D ^ (-(2 * P₀.γ)) * D)) := by gcongr
      _ = δ * (D ^ (-(2 * P₀.γ)) * D * D ^ 2) := by ring
      _ = _ := by rw [h7]
  have : δ * T * 20 = ε * T := by rw [hδ]; ring
  have : 0 < δ * T := by positivity
  linarith
#print axioms D17_exposed
#print axioms D17_raw_hyps
#print axioms visited_sum
#print axioms terminals_small
end FH
