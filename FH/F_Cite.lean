/-
FH.F_Cite: Lemma F.1 of the working text.md, citations encoded as applications.
`Need_…` = a cited statement in local form. `Core_…` = an analytic step of the proof that is not checked.
Also: Lemma F.2 proved outright; the constants `FixOk` are satisfiable.
-/
import FH.F_Tiles
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (rk : RankRule) (X : Fixd)

/-! ## The fixed constants are satisfiable (Lemma 0.2 at `η₀ = 1/10`, `x = 1/20`) -/
def satP : Params where
  τ := 1
  μ := 0
  ν := 1
  p := 1
  γ := 19/40
  σ := 1/60800000
  ζ := 1 - 1/800
  θ₁ := 1/400
  p₁ := 19/20
  ε₀ := 0
  h₀ := 1/400
  C₀ := 1
  B := 2^20
  K := 256
  hτ := one_pos
def satX : Fixd where
  P₀ := satP
  η₀ := 1/10
  κ₁ := 5/12
  κd := 1/608000
  c₁ := 1/15200
  d := 1/20
  cgap := 1/4
  C₁ := 1
  C₂ := 1
  Cadm := 1
  C4 := 1
  Cst := 1
  pst := 1
theorem fix_sat : FixOk satX := by
  constructor <;> simp only [satX, satP, Params.ξ₁, Params.δ, b₀] <;> norm_num
  · exact ⟨8, by norm_num⟩
  · exact ⟨20, by norm_num⟩

/-! ## Sequences -/
variable {rk X}
theorem Sq.sub {c : ℕ → Case} (h : Sq rk X c) {s : ℕ → ℕ} (hs : StrictMono s) : Sq rk X (c ∘ s) :=
  ⟨h.top.comp hs.tendsto_atTop, fun _ => h.pri _, fun _ => h.rate _, fun _ => h.pos _⟩
theorem dich (p : ℕ → Prop) : (∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, p (s n)) ∨ ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, ¬ p (s n) := by
  by_cases h : ∃ᶠ n in atTop, p n
  · exact .inl (extraction_of_frequently_atTop h)
  · exact .inr (extraction_of_eventually_atTop (not_frequently.1 h))
/-- "no sequence of failures" -/
theorem ev_of_sub {p : ℕ → Prop} (h : ∀ s : ℕ → ℕ, StrictMono s → (∀ n, ¬ p (s n)) → False) : ∀ᶠ n in atTop, p n := by
  by_contra hc
  obtain ⟨s, hs, hp⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  exact h s hs hp

theorem amp_pos (P : Params) (H : ℝ≥0∞) {s : ℝ} (hs : 0 < s) : 0 < amp P H s := lt_max_of_lt_left (Real.rpow_pos_of_pos hs _)
theorem amp_le (P : Params) (H : ℝ≥0∞) (s : ℝ) : amp P H s ≤ max (s ^ (-P.γ)) (s ^ (-P.θ₁)) := max_le_max le_rfl (min_le_left _ _)

theorem hyp_a {c : ℕ → Case} (h : Sq rk X c) (hX : FixOk X) : Tendsto (fun n => (c n).a) atTop (𝓝 0) := by
  have hs := hX.g11
  have g0 : 0 < X.P₀.γ := by linarith [hX.g12.2.2, hs.1, hs.2.2.2.2.1]
  have t0 : 0 < X.P₀.θ₁ := by linarith [hs.1, hs.2.2.2.2.1]
  have hm := ((tendsto_rpow_neg_atTop g0).max (tendsto_rpow_neg_atTop t0)).comp h.top
  rw [max_self] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [h.top.eventually_gt_atTop 0] with n hn using (amp_pos _ _ hn).le
  · refine Eventually.of_forall fun n => ?_
    obtain ⟨_, e1, _, _, e2, _⟩ := (h.pri n).same
    have := amp_le (c n).P (c n).H (c n).D
    rw [e1, e2] at this; exact this

/-! ## Test 5 is the first half of (E15) -/
/-- the sum in (E15) for tile values `om`, amplitude `a`, last level `J` -/
def E15sum (α a : ℝ) (J : ℕ) (om : Tile → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (α * j) * ∑ T ∈ tilesAt j, min (2 ^ j * om T ^ 2) (|om T| / (a * 2 ^ j))

theorem mem_tilesAt {j : ℕ} {T : Tile} : T ∈ tilesAt j ↔ T.j = j ∧ T.k1 < 2 ^ j ∧ T.k2 < 2 ^ j := by
  obtain ⟨f, i, a, b⟩ := T
  simp only [tilesAt, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, Prod.exists, Tile.mk.injEq]
  constructor
  · rintro ⟨f, x, y, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨f, a, b, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩

theorem sum_allTiles (B : ℕ) (Q : Box) (y : Tile → ℝ) :
    ∑ T ∈ allTiles B Q, y T = ∑ j ∈ Finset.range (lastLevel B Q.s + 1), ∑ T ∈ tilesAt j, y T := by
  unfold allTiles
  refine Finset.sum_biUnion ?_
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro T h1 h2
  exact hij ((mem_tilesAt.1 h1).1.symm.trans (mem_tilesAt.1 h2).1)

/-- the pointwise identity `r³h(F/r²)/(a²s³) = min(2^jω², 2^{-j}|ω|/a)`, `ω = F/(as²)`, `r = s/2^j` -/
theorem h_scale {a s k F : ℝ} (ha : 0 < a) (hs : 0 < s) (hk : 0 < k) :
    (s / k) ^ 3 * hfun (F / (s / k) ^ 2) / (a ^ 2 * s ^ 3) = min (k * (F / (a * s ^ 2)) ^ 2) (|F / (a * s ^ 2)| / (a * k)) := by
  unfold hfun
  have e : ∀ x y : ℝ, (s / k) ^ 3 * min x y / (a ^ 2 * s ^ 3) = min ((s / k) ^ 3 * x / (a ^ 2 * s ^ 3)) ((s / k) ^ 3 * y / (a ^ 2 * s ^ 3)) := by
    intro x y
    rw [mul_min_of_nonneg _ _ (by positivity), min_div_div_right (by positivity)]
  rw [e, abs_div, abs_div, abs_of_pos (by positivity : 0 < (s / k) ^ 2), abs_of_pos (by positivity : 0 < a * s ^ 2)]
  congr 1 <;> field_simp

theorem E15_of_test5 (P : Params) (H : ℝ≥0∞) {Q : Box} {lam : Record} (hs : 0 < Q.s) (h : test5 P (tol₀ P) H Q lam) :
    E15sum P.σ (amp P H Q.s) (lastLevel P.B Q.s) (fun T => flux P Q lam T / (amp P H Q.s * Q.s ^ 2)) ≤ 1 := by
  have ha := amp_pos P H hs
  unfold test5 at h
  rw [sum_allTiles, Finset.sum_div] at h
  refine le_trans (le_of_eq ?_) h
  unfold E15sum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hk : (0 : ℝ) < 2 ^ j := by positivity
  have hw : T.width Q = Q.s / 2 ^ j := by unfold Tile.width; rw [(mem_tilesAt.1 hT).1]
  have e : (2 : ℝ) ^ (P.σ * j) = (Q.s / (Q.s / 2 ^ j)) ^ P.σ := by
    rw [div_div_cancel₀ hs.ne', mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  rw [hw, ← h_scale ha hs hk, e]
  unfold TT; ring

/-! ## Lemma F.2, proved -/
theorem sum_kids (j : ℕ) (y : Tile → ℤ) : ∑ T ∈ tilesAt (j + 1), y T = ∑ T ∈ tilesAt j, ((kids T).map y).sum := by
  have ex : ∀ i (z : Tile → ℤ), ∑ T ∈ tilesAt i, z T = ∑ f : Face, ∑ a ∈ Finset.range (2 ^ i), ∑ b ∈ Finset.range (2 ^ i), z ⟨f, i, a, b⟩ := by
    intro i z
    unfold tilesAt
    rw [Finset.sum_image]
    · simp [Finset.sum_product]
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simpa using h
  have two : ∀ (m : ℕ) (z : ℕ → ℤ), ∑ a ∈ Finset.range (2 * m), z a = ∑ a ∈ Finset.range m, (z (2 * a) + z (2 * a + 1)) := by
    intro m z
    induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [ex, ex]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pow_succ, mul_comm, two]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [two, two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

open Classical in
theorem KP_eq (Q : Box) (lam : Record) (T : Tile) :
    (KP Q lam T : ℤ) = (lam.acts.map fun a => if a.f = T.f then (if a.foot ∈ T.region Q then (1 : ℤ) else 0) else 0).sum := by
  unfold KP onTile
  induction lam.acts with
  | nil => rfl
  | cons a l ih =>
    by_cases h1 : a.f = T.f <;> by_cases h2 : a.foot ∈ T.region Q <;> simp_all [add_comm]

/-- every incidence is counted on exactly one tile of each level -/
theorem sum_KP {Q : Box} (h : Q.OnLattice) {lam : Record} (hw : WellFormed Q lam) (ha : lam.added = []) (j : ℕ) :
    ∑ T ∈ tilesAt j, (KP Q lam T : ℤ) = lam.acts.length := by
  classical
  induction j with
  | zero =>
    have ex : ∑ T ∈ tilesAt 0, (KP Q lam T : ℤ) = ∑ f : Face, (KP Q lam ⟨f, 0, 0, 0⟩ : ℤ) := by
      unfold tilesAt; rw [Finset.sum_image]
      · simp
      · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simpa using h
    rw [ex]
    simp only [KP, onTile_top hw ha]
    induction lam.acts with
    | nil => simp
    | cons a l ih =>
      have : ∀ f : Face, (((a :: l).filter fun a => a.f = f).length : ℤ) = (if a.f = f then 1 else 0) + ((l.filter fun a => a.f = f).length : ℤ) := by
        intro f; by_cases h : a.f = f <;> simp [h, add_comm]
      simp only [this, Finset.sum_add_distrib, ih]; simp [add_comm]
  | succ j ih =>
    rw [sum_kids, ← ih]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨rfl, h1, h2⟩ := mem_tilesAt.1 hT
    simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, KP_eq]
    symm
    apply list_sum_map_add4
    intro a
    by_cases hf : a.f = T.f
    · have := region_split h T h1 h2 a.foot ℤ 1
      simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      simp only [hf, if_true]; convert this
    · simp [hf]

theorem abs_dn_le (u : Unit1) : |u.dn| ≤ 2 := by
  obtain ⟨x, a, b⟩ := u; cases a <;> cases b <;> simp [Unit1.dn, Letter.n]
theorem abs_sumDn_le (l : List Action) : |sumDn l| ≤ 2 * l.length := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    have : sumDn (a :: l) = a.u.dn + sumDn l := by simp [sumDn]
    rw [this]; push_cast [List.length_cons]
    exact (abs_add_le _ _).trans (by linarith [abs_dn_le a.u])

theorem count_bd (R : Finset Site) (w : Word) : 0 ≤ count R w ∧ count R w ≤ 2 * R.card := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by cases w x <;> decide
  · have := Finset.sum_le_card_nsmul R (fun x => (w x).n) 2 fun x _ => by
      show (w x).n ≤ 2
      cases w x <;> decide
    simpa [count, mul_comm] using this

theorem card_sites (Q : Box) : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]

theorem amp_le_one (hX : FixOk X) {P : Params} (hP : SameP X.P₀ P) (H : ℝ≥0∞) {s : ℝ} (hs : 1 ≤ s) : amp P H s ≤ 1 := by
  have g := hX.g11
  refine (amp_le P H s).trans (max_le ?_ ?_) <;> apply Real.rpow_le_one_of_one_le_of_nonpos hs
  · rw [hP.2.1]; linarith [hX.g12.2.2, g.1, g.2.2.2.2.1]
  · rw [hP.2.2.2.2.1]; linarith [g.1, g.2.2.2.2.1]
theorem B_ge (hX : FixOk X) {P : Params} (hP : SameP X.P₀ P) : 256 ≤ (P.B : ℝ) := by
  have hb := hX.bb
  rw [← hP.2.2.2.2.2.2.2.2.1] at hb
  have : b₀ ≤ P.B := Nat.le_of_dvd (by obtain ⟨n, hn⟩ := hb.2; rw [hn]; positivity) hb.1
  exact_mod_cast this
theorem cube_L {Q : Box} (hc : Q.IsCube) (h : 256 ≤ Q.s) : Q.s / 2 ≤ Q.L1 ∧ (Q.L1 : ℝ) ≤ 3 / 2 * Q.s ∧ Q.L1 = Q.L2 := by
  have := abs_le.1 hc.2.2.1; norm_num [b₀] at this
  exact ⟨by linarith, by linarith, hc.2.1⟩

/-- Lemma F.2, both claims, for every admitted wall. `F_2` holds outright. -/
theorem F_2_proved (hX : FixOk X) : F_2 X := by
  refine ⟨20, by norm_num, fun P H Q lam hP hs1 hB hc _ had => ⟨?_, fun hr => ?_⟩⟩
  · have hs : 0 < Q.s := by linarith
    have hσ : 0 < P.σ := by rw [hP.2.2.1]; exact hX.g11.1
    have hK := sum_KP hc.1 had.1 had.2.1 (lastLevel P.B Q.s)
    have h2 : ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T : ℕ) : ℝ) ≤ 1 * Q.s ^ (2 + 3 * P.σ) := had.2.2.2.1
    have hK' : ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T : ℕ) : ℝ) = lam.acts.length := by exact_mod_cast hK
    rw [hK'] at h2
    have h3' : |(sumDn lam.acts : ℝ)| ≤ 2 * lam.acts.length := by exact_mod_cast abs_sumDn_le lam.acts
    obtain ⟨_, hL, e⟩ := cube_L hc ((B_ge hX hP).trans hB)
    have c1 := count_bd Q.sites lam.whi
    have c2 := count_bd Q.sites lam.wlo
    have c1' : (count Q.sites lam.whi : ℝ) ≤ 2 * (Q.L1 * Q.L2) := by rw [← card_sites]; exact_mod_cast c1.2
    have c2' : (count Q.sites lam.wlo : ℝ) ≤ 2 * (Q.L1 * Q.L2) := by rw [← card_sites]; exact_mod_cast c2.2
    have c3 : (0 : ℝ) ≤ count Q.sites lam.whi := by exact_mod_cast c1.1
    have c4 : (0 : ℝ) ≤ count Q.sites lam.wlo := by exact_mod_cast c2.1
    have hp : Q.s ^ 2 ≤ Q.s ^ (2 + 3 * P.σ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
    have hL2 : (Q.L1 : ℝ) * Q.L2 ≤ 9 / 4 * Q.s ^ 2 := by
      rw [← e]; nlinarith [Nat.cast_nonneg (α := ℝ) Q.L1]
    unfold netCount; push_cast
    have := abs_le.1 h3'
    rw [abs_le]; constructor <;> linarith
  · have hs : 0 < Q.s := by linarith
    have ha := amp_pos P H hs
    have ha1 := amp_le_one hX hP H hs1
    have h5 := E15_of_test5 P H hs (had.2.2.2.2.2.2 hr).1
    have hD : 0 < amp P H Q.s * Q.s ^ 2 := by positivity
    have each : ∀ T ∈ tilesAt 0, |flux P Q lam T| ≤ amp P H Q.s * Q.s ^ 2 := by
      intro T hT
      set om := fun T => flux P Q lam T / (amp P H Q.s * Q.s ^ 2)
      have nn : ∀ j, ∀ T ∈ tilesAt j, 0 ≤ min ((2 : ℝ) ^ j * om T ^ 2) (|om T| / (amp P H Q.s * 2 ^ j)) :=
        fun j T _ => le_min (by positivity) (by positivity)
      have l0 := (Finset.single_le_sum (f := fun j : ℕ => (2 : ℝ) ^ (P.σ * j) * ∑ T ∈ tilesAt j,
        min ((2 : ℝ) ^ j * om T ^ 2) (|om T| / (amp P H Q.s * 2 ^ j)))
        (fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg (nn j))) (Finset.mem_range.2 (Nat.succ_pos (lastLevel P.B Q.s)))).trans h5
      have l1 := (Finset.single_le_sum (nn 0) hT).trans (by simpa using l0)
      have : |om T| ≤ 1 := by
        rcases min_le_iff.1 l1 with h | h
        · have h' : om T ^ 2 ≤ 1 := by simpa using h
          exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
        · have h' : |om T| / amp P H Q.s ≤ 1 := by simpa using h
          rw [div_le_one ha] at h'; exact h'.trans ha1
      simp only [om] at this
      rwa [abs_div, abs_of_pos hD, div_le_one hD] at this
    rw [netCount_eq_flux P had.1 had.2.1, tilesAt_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ => each ⟨f, 0, 0, 0⟩ (mem_tilesAt.2 (by simp))).trans ?_)
    have : (Finset.univ : Finset Face).card = 6 := by decide
    rw [this]; simp only [nsmul_eq_mul]; push_cast; linarith

#print axioms F_2_proved
#print axioms fix_sat
end FH
