/-
FH.PA_F0: **the starting family `F_0` as a definite object**: marked configurations of A.5 for the letters of FH.PA_Let on the torus `d × d × J` (rescaled time, slab 1), signed weight at the complex field `y = (b₁, b₂, v, s)`,
`ν_Z` with the extra factors of  (`e^{c₁ d}` per vertex, `e^{6 v_*·length}` per failed piece), `π_Z`, `f_Z` of (A27) with the veto and the fair bit, the markers of Lemma B.2. The factor `g` of a pin is in the path measure.
PROVED: (C3) for the coefficients with `k_Z` (`f0_le`: item 2 of A.10 for the full field), analyticity in `y` (`f0_diff`), `π_Z` with the bit is a probability measure (`F0_prob`). NAMED: see FH.PA_Pref. No axioms, no `sorry`.
-/
import FH.PA_PM
open MeasureTheory FH.C FH.AR FH.HI
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PA
open Classical in
/-- the sites with the lexicographic order of `FH.P.ord` -/
def Sl (d : ℕ) := Fin d × Fin d
instance (d) : Fintype (Sl d) := inferInstanceAs (Fintype (Fin d × Fin d))
instance (d) : LinearOrder (Sl d) := LinearOrder.lift' (FH.P.ord (FHG.tor d)) (FH.P.ord_inj (FHG.tor d))

section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
/-- admissible field radius `y_*` and the factor `c₁` per degree -/
def ysF : ℝ := 1 / 8
/-- **the marked system**: letters of A.5 in the site basis, for the generator times `τ` (rescaled time). The entry of a crossed letter is in `m1`; `c₁ = y_*`; the diagonal rate of a failed label is lowered by `6 y_*` -/
def Ysy : Sys (Sl d) where
  Λ := b.Λ
  fin := inferInstance
  dec := inferInstance
  succ := b.succ
  e := b.lab .e
  he := by unfold SBas.succ; exact decide_eq_true ⟨_, rfl⟩
  par := fun i => if b.succ i then 0 else b.par i
  hpar := fun i h => if_pos h
  en := fun i => if b.succ i then 0 else D.τ * (b.en i / (D.aStar * ε ^ 2)) - 6 * ysF
  hen := fun i h => if_pos h
  q := b.q
  ι := Lt (FHG.tor d)
  cnt := inferInstance
  deg := Lt.deg
  X := fun l => l.X D
  m0 := fun l β α => if l.skew then 0 else (D.τ * Real.exp (ysF * l.deg) : ℝ) * sit b (FHG.tor d) (l.mat D ε hor) β α
  m1 := fun l β α => if l.skew then (D.τ * Real.exp (ysF * l.deg) : ℝ) * sit b (FHG.tor d) (l.mat D ε hor) β α else 0
  B := Empty
  finB := inferInstance
  ends := Empty.elim
  C := Empty.elim
local notation "𝐘" => Ysy b ε hor d
/-- failed time integral of the vertical charge -/
def qin (J : ℕ) (ω : 𝐘.Ω) : ℝ := ∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => b.q l
/-- **signed weight at the field `y`** without the powers of `g` -/
def swF (y : C.Fld) (ω : 𝐘.Ω) : ℂ :=
  (∏ k, sg (sgnv ω k) * ((D.τ : ℂ) * Lt.fy y (ω.1.2.1 k).1 * sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1)) *
    Complex.exp (-(∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => 𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) + y 2 * qin b ε hor d J ω)
/-- constants of (A24), (A25): `C_* = 18`, `g/t` in rescaled time -/
def gtF (D : Local) (ε : ℝ) : ℝ := D.τ * D.g / ε ^ 2
abbrev GZ (κ : ℝ) (Z : Finset (Sl d × Fin J)) : ℝ≥0∞ := GamZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z
/-- cell graph -/
def nbS (x y : Sl d) : Prop := (nxt (J := 1) (x, 0) 0).1 = y ∨ (nxt (J := 1) (y, 0) 0).1 = x ∨ (nxt (J := 1) (x, 0) 1).1 = y ∨ (nxt (J := 1) (y, 0) 1).1 = x
open Classical in
/-- `S_Z`: `Z` and the midpoints of the edges that meet it -/
def SZr (Z : Finset (Sl d × Fin J)) : Finset (RC d J) := Finset.univ.filter fun c => match c.2 with
  | none => c.1 ∈ Z | some k => c.1 ∈ Z ∨ nxt c.1 k ∈ Z

/-! ### markers (Lemma B.2) -/
/-- level of a time: the bit `χ_Z` -/
def lvl (χ : Bool) (u : ℝ) : ℤ := if χ then ⌈u⌉ else ⌊u⌋
/-- `D = n^a - n` of a failed label, proxy `e` -/
def Dfl (o : Option b.Λ) : ℤ := o.elim 0 fun l => b.nu' l
open Classical in
/-- actual change of the doubled up count at `x`, minus the source; least total flow with this divergence inside `X` -/
def flw (X : Finset (Sl d)) (δ : Sl d → ℤ) : ℕ := sInf {n | ∃ φ : FH.P.Bd (FHG.tor d) → ℤ, (∀ e, φ e ≠ 0 → FH.P.bfs e ∈ X ∧ FH.P.bsn e ∈ X) ∧ (∑ e, (φ e).natAbs) = n ∧
  ∀ x ∈ X, (∑ e, if FH.P.bsn e = x then φ e else 0) - (∑ e, if FH.P.bfs e = x then φ e else 0) = δ x}
open Classical in
/-- **the mark list `G_Z(θ)`**, `θ = (ω, χ)` -/
def mkF (θ : 𝐘.Ω × Bool) : Finset (Mrk d) :=
  let ω := θ.1
  let src (k : Fin ω.1.1) (x : Sl d) : ℤ := (ω.1.2.1 k).1.src
  let lv (k : Fin ω.1.1) : ℝ := lvl θ.2 (ω.2 k)
  let dnp (k : Fin ω.1.1) (x : Sl d) : ℤ := (b.prox ((ω.1.2.1 k).2.2 x)).n - (b.prox ((ω.1.2.1 k).2.1 x)).n - src k x
  let dna (k : Fin ω.1.1) (x : Sl d) : ℤ := b.nu' ((ω.1.2.1 k).2.2 x) - b.nu' ((ω.1.2.1 k).2.1 x) - src k x
  -- vertices: units, stations, spokes; spatial edges at the first site of `X`
  (Finset.univ.biUnion fun k : Fin ω.1.1 => (𝐘.X (ω.1.2.1 k).1).biUnion fun x =>
    {.un x (ω.2 k) (b.prox ((ω.1.2.1 k).2.1 x)) (b.prox ((ω.1.2.1 k).2.2 x)) (src k x), .ps (x, lv k)} ∪
    ((Finset.range (max 1 (dnp k x).natAbs)).image fun l => .ed (x, ω.2 k) (x, lv k) (3 * k, x, l)) ∪
    (if ∀ x' ∈ 𝐘.X (ω.1.2.1 k).1, x ≤ x' then (Finset.range (flw d (𝐘.X (ω.1.2.1 k).1) (dna k) + (𝐘.X (ω.1.2.1 k).1).card - 1)).image fun l => .ed (x, lv k) (x, lv k) (3 * k + 1, x, l) else ∅)) ∪
  -- vertical steps of the failed wires; a null tether when `D = 0`
  (Finset.univ.biUnion fun c : Sl d × Fin J => let o := stt ω (if θ.2 then ((c.2 : ℕ) : ℝ) else ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ)) c.1
    if o = none then ∅ else {.ps (c.1, ((c.2 : ℕ) : ℝ)), .ps (c.1, ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ))} ∪
      (Finset.range (max 1 (Dfl b o).natAbs)).image fun l => .ed (c.1, ((c.2 : ℕ) : ℝ)) (c.1, ((((c.2 : ℕ) + 1) % J : ℕ) : ℝ)) (2, c.1, l))
/-- **veto**: "no ordinary move touches a site while it is failed" (free pins too), and the path has the proxy `e` there -/
def veto (ω : Hs d) (θ : 𝐘.Ω) : Prop :=
  (∀ i x, isMk (ω.1.2.2 i) = false → (tu (ω.1.2.2 i) x).isSome = true → stt θ (ω.2 i) (x : Sl d) = none) ∧
  ∀ x : Sl d, ∀ t : ℝ, 0 < t → t < J → stt θ t x ≠ none → vl ω x t = .e
open Classical in
/-- **`f_Z`** (A27) -/
def f0 (κ : ℝ) (Z : Finset (Sl d × Fin J)) (ω : Hs d) (θ : 𝐘.Ω) (y : C.Fld) : ℂ :=
  ((GZ b ε P hor d J κ Z).toReal : ℂ) * ((AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ : ℝ) * (swF b ε P hor d J y θ / jet (P.τ * P.μ) (J * 1) θ) * if veto b ε hor d J ω θ then 1 else 0
instance : Countable (Finset (Sl d × Fin J)) := Finite.to_countable
/-- **the starting family**: connected footprints with `0 < Γ_Z < ∞`; `m_Z = |Z|`, `b_Z = 𝖠_Z = Γ_Z`, no flags -/
def F0 (κ g : ℝ) : Fam (pm P hor d J) g where
  ι := {Z : Finset (Sl d × Fin J) // Z.Nonempty ∧ FH.A.Hist.CConn (cadj (nbS d) J true) Z ∧ GZ b ε P hor d J κ Z ≠ 0 ∧ GZ b ε P hor d J κ Z ≠ ⊤}
  lab Z := { S := SZr d J Z.1
             m := Z.1.card
             Θ₀ := 𝐘.Ω × Bool
             π₀ := (piZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z.1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)
             marks := mkF b ε hor d J
             nF := Empty
             x := Empty.elim
             r := Empty.elim
             f := fun ω _ θ _ y => f0 b ε P hor d J κ Z.1 ω θ.1 y
             A := (GZ b ε P hor d J κ Z.1).toReal }

/-! ## bounds that are finite-dimensional -/
lemma q_le (i : b.Λ) : |b.q i| ≤ 6 := by
  obtain ⟨p, hp⟩ : ∃ p, b.u i p ≠ 0 := by
    by_contra h; push_neg at h; have := b.ortho i i; simp [h] at this
  have h1 := b.hnu i p hp; have h2 := b.hnd i p hp
  have c1 : ∀ a : Loc, nup a ≤ 4 := fun a => (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have c2 : ∀ a : Loc, ndn a ≤ 4 := fun a => (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have a1 := c1 p.1; have a2 := c1 p.2; have a3 := c2 p.1; have a4 := c2 p.2
  have b1 : -4 ≤ b.nu' i + b.nd' i := by omega
  have b2 : b.nu' i + b.nd' i ≤ 12 := by omega
  have b1' : (-4:ℝ) ≤ b.nu' i + b.nd' i := by exact_mod_cast b1
  have b2' : (b.nu' i + b.nd' i : ℝ) ≤ 12 := by exact_mod_cast b2
  unfold SBas.q; rw [abs_le]; constructor <;> linarith
/-- displacement at most the degree -/
lemma dsp_le {s : FHG.Shape} (l : Lt s) : |(l.dsp true : ℝ)| + |(l.dsp false : ℝ)| ≤ l.deg := by
  have key : ∀ L : List (At s), |((L.map fun a => if a.1.1.2 = true then dA s a else 0).sum : ℤ)| + |((L.map fun a => if a.1.1.2 = false then dA s a else 0).sum : ℤ)| ≤ (L.length : ℤ) := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
      have h : |dA s a| ≤ 1 := by unfold dA; split_ifs <;> simp
      cases a.1.1.2
      · simp only [Bool.false_eq_true, if_false, if_true, zero_add]
        have := abs_add_le (dA s a) (L.map fun a => if a.1.1.2 = false then dA s a else 0).sum; linarith
      · simp only [Bool.true_eq_false, if_false, if_true, zero_add]
        have := abs_add_le (dA s a) (L.map fun a => if a.1.1.2 = true then dA s a else 0).sum; linarith
  have len : ∀ L : List (At s × At s), (L.flatMap fun q => [q.1, q.2]).length = 2 * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; ring
  suffices h : |l.dsp true| + |l.dsp false| ≤ (l.deg : ℤ) by exact_mod_cast h
  rcases l with a | p | e | p | p | p | p | p
  · exact key [a]
  · exact key [p.1, p.2]
  · exact (key []).trans (by simp [Lt.deg])
  · simp only [Lt.dsp, Lt.deg]; cases p.1.1.2 <;> cases p.2 <;> simp
  · simp only [Lt.dsp, Lt.deg]; cases p.1.1.2 <;> cases p.2 <;> simp
  · exact (key []).trans (by simp [Lt.deg])
  · refine (key (p.1 :: p.2.1 ++ p.2.2.flatMap fun q => [q.1, q.2])).trans (le_of_eq ?_)
    simp only [Lt.deg, List.length_append, List.length_cons, len]; push_cast; ring
  · have h := key (p.1.1 :: p.1.2 :: p.2.flatMap fun q => [q.1, q.2])
    rw [show (((p.1.1 :: p.1.2 :: p.2.flatMap fun q => [q.1, q.2]).length : ℕ) : ℤ) = ((2 * (p.2.length + 1) : ℕ) : ℤ) by simp only [List.length_cons, len]; push_cast; ring] at h
    simp only [Lt.dsp, Lt.hops, Lt.deg]; exact h
lemma fy_le {s : FHG.Shape} {y : C.Fld} (hy : ‖y‖ ≤ ysF) (l : Lt s) : ‖l.fy y‖ ≤ Real.exp (ysF * l.deg) := by
  have c : ∀ i, ‖y i‖ ≤ ysF := fun i => (norm_le_pi_norm y i).trans hy
  have y0 : (0:ℝ) ≤ ysF := by unfold ysF; norm_num
  have h2 : ‖(if l.skew then y 3 else 1 : ℂ)‖ ≤ 1 := by
    split_ifs
    · exact (c 3).trans (by unfold ysF; norm_num)
    · simp
  have h1 : (y 0 * (l.dsp true : ℂ) + y 1 * (l.dsp false : ℂ)).re ≤ ysF * l.deg := by
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
    have := mul_le_mul_of_nonneg_right (c 0) (abs_nonneg (l.dsp true : ℝ)); have := mul_le_mul_of_nonneg_right (c 1) (abs_nonneg (l.dsp false : ℝ))
    have := mul_le_mul_of_nonneg_left (dsp_le l) y0; nlinarith
  unfold Lt.fy; rw [norm_mul, Complex.norm_exp]
  calc _ ≤ Real.exp (ysF * l.deg) * 1 := mul_le_mul (Real.exp_le_exp.2 h1) h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_one _
lemma stt_int (ω : 𝐘.Ω) (F : b.Λ → ℝ) (a c : ℝ) : IntervalIntegrable (fun t => ∑ x, (stt ω t x).elim 0 F) volume a c := by
  have m := stt_meas (Y := 𝐘) ω fun η => ∑ x, (η x).elim 0 F
  obtain ⟨B, hB⟩ : ∃ B, ∀ η : Sl d → Option b.Λ, |∑ x, (η x).elim 0 F| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun η : Sl d → Option b.Λ => |∑ x, (η x).elim 0 F|).bddAbove
    exact ⟨B, fun η => hB ⟨η, rfl⟩⟩
  exact (intervalIntegrable_const (c := B)).mono_fun' m.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hB _)
/-- **`|w| ≤ |w|_jet` for all complex fields `|y| ≤ y_*`** (): with the extra factors, `ν_Z` does not depend on the fields -/
theorem swF_le (hτ : 0 < D.τ) {y : C.Fld} (hy : ‖y‖ ≤ ysF) (ω : 𝐘.Ω) : ‖swF b ε P hor d J y ω‖ ≤ jet (P.τ * P.μ) (J * 1) ω := by
  unfold swF jet
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
  · rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
    rw [norm_mul, norm_sg, one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    set l := (ω.1.2.1 k).1
    set z := sit b (FHG.tor d) (l.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1
    have e : ‖𝐘.m0 l (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖𝐘.m1 l (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ = D.τ * Real.exp (ysF * l.deg) * ‖z‖ := by
      have n : ‖((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z‖ = D.τ * Real.exp (ysF * l.deg) * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      show ‖(if l.skew then (0:ℂ) else ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z)‖ + ‖(if l.skew then ((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * z else (0:ℂ))‖ = _
      split_ifs
      · rw [norm_zero, zero_add, n]
      · rw [norm_zero, add_zero, n]
    rw [e]
    have := fy_le hy l
    gcongr
  · unfold decay
    rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ?_
    rw [mul_one]
    have r : (-((∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => 𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) : ℂ) + y 2 * (qin b ε hor d J ω : ℂ)).re =
        -(∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => 𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l) + (y 2).re * qin b ε hor d J ω := by simp
    rw [r]
    have i1 := stt_int b ε hor d ω (fun l => 𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l) 0 J
    have i2 := stt_int b ε hor d ω (fun l => b.q l) 0 J
    have i3 := stt_int b ε hor d ω (fun l => 𝐘.en l - P.τ * P.μ * b.q l) 0 J
    unfold qin
    have e1 := intervalIntegral.integral_add i1.neg (i2.const_mul (y 2).re)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    refine le_of_eq_of_le e1.symm ?_
    refine intervalIntegral.integral_mono_on (Nat.cast_nonneg J) (i1.neg.add (i2.const_mul _)) i3.neg fun t _ => ?_
    simp only [Pi.neg_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    cases stt ω t x with
    | none => simp
    | some l =>
      show -(𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l) + (y 2).re * b.q l ≤ -(𝐘.en l - P.τ * P.μ * b.q l)
      have h1 : |(y 2).re| ≤ ysF := (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm y 2).trans hy)
      have h2 := q_le b l
      have h3 : (y 2).re * b.q l ≤ ysF * 6 := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by unfold ysF; norm_num))
      linarith
open Classical in
/-- **A.10(2) for the definite family**: `|f_Z| ≤ Γ_Z e^{-κ k_Z}`, every history, every `|y| ≤ y_*` -/
theorem f0_le (hτ : 0 < D.τ) (hg : 0 ≤ D.g) {κ : ℝ} {Z : Finset (Sl d × Fin J)} (ω : Hs d) (θ : 𝐘.Ω) {y : C.Fld} (hy : ‖y‖ ≤ ysF) :
    ‖f0 b ε P hor d J κ Z ω θ y‖ ≤ (GZ b ε P hor d J κ Z).toReal * Real.exp (-(κ * kZ 18 1 J Z θ)) := by
  unfold f0
  have hT := Tfail_nonneg (Y := 𝐘) (β := J*1) (by positivity) θ
  have h1 : ‖swF b ε P hor d J y θ / (jet (P.τ * P.μ) (J * 1) θ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (jet_nonneg _ _ _)]
    exact div_le_one_of_le₀ (swF_le b ε P hor d J hτ hy _) (jet_nonneg _ _ _)
  have h2 : (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ ≤ Real.exp (-(κ * kZ 18 1 J Z θ)) := by
    unfold AR.tilt; rw [← Real.exp_neg]; refine Real.exp_le_exp.2 ?_
    have : 0 ≤ gtF D ε * Tfail (J*1) θ / 16 := by unfold gtF; positivity
    linarith
  have h3 : ‖(if veto b ε hor d J ω θ then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp
  have p := (AR.tilt_pos (κ := κ) (Cs := 18) (τ := 1) (gt := gtF D ε) (M := J) (Z := Z) θ).le
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (inv_nonneg.2 p)]
  have q := inv_nonneg.2 p
  calc _ ≤ (GZ b ε P hor d J κ Z).toReal * (AR.tilt κ 18 1 (gtF D ε) J Z θ)⁻¹ * 1 * 1 := mul_le_mul (mul_le_mul le_rfl h1 (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg q)) h3 (norm_nonneg _) (by rw [mul_one]; exact mul_nonneg ENNReal.toReal_nonneg q)
    _ ≤ _ := by rw [mul_one, mul_one]; gcongr
lemma dprod {ι : Type} (s : Finset ι) (f : ι → C.Fld → ℂ) (h : ∀ i, Differentiable ℂ (f i)) : Differentiable ℂ fun y => ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
/-- the coefficients are entire in `y` -/
theorem f0_diff {κ : ℝ} {Z : Finset (Sl d × Fin J)} (ω : Hs d) (θ : 𝐘.Ω) : Differentiable ℂ (f0 b ε P hor d J κ Z ω θ) := by
  have c : ∀ i, Differentiable ℂ fun y : C.Fld => y i := fun i => differentiable_apply i
  have h : ∀ l : Lt (FHG.tor d), Differentiable ℂ fun y : C.Fld => l.fy y := fun l => by
    unfold Lt.fy
    have h1 : Differentiable ℂ fun y : C.Fld => y 0 * (l.dsp true : ℂ) + y 1 * (l.dsp false : ℂ) := ((c 0).mul_const _).add ((c 1).mul_const _)
    have h2 : Differentiable ℂ fun y : C.Fld => if l.skew then y 3 else (1:ℂ) := by
      split_ifs
      · exact c 3
      · exact differentiable_const _
    exact h1.cexp.mul h2
  have w : Differentiable ℂ fun y => swF b ε P hor d J y θ := by
    unfold swF
    have h1 : Differentiable ℂ fun y : C.Fld => (-(∫ t in (0:ℝ)..J, ∑ x, (stt θ t x).elim 0 fun l => 𝐘.en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) + y 2 * qin b ε hor d J θ : ℂ) :=
      (differentiable_const _).add ((c 2).mul_const _)
    have h2 : Differentiable ℂ fun y : C.Fld => ∏ k, sg (sgnv θ k) * ((D.τ : ℂ) * Lt.fy y (θ.1.2.1 k).1 * sit b (FHG.tor d) ((θ.1.2.1 k).1.mat D ε hor) (θ.1.2.1 k).2.2 (θ.1.2.1 k).2.1) := by
      refine dprod _ _ fun k => ?_
      have := h (θ.1.2.1 k).1
      exact ((this.const_mul _).mul_const _).const_mul _
    exact h2.mul h1.cexp
  unfold f0
  simp only [div_eq_mul_inv]
  exact ((w.mul_const _).const_mul _).mul_const _
/-- `π_Z` with the fair bit is a probability measure -/
theorem F0_prob (κ g : ℝ) (Z : (F0 b ε P hor d J κ g).ι) : IsProbabilityMeasure ((F0 b ε P hor d J κ g).lab Z).π₀ := by
  haveI : IsProbabilityMeasure (piZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z.1) := ⟨piZ_prob Z.2.2.2.1 Z.2.2.2.2⟩
  haveI : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := ⟨by
    rw [Measure.smul_apply, Measure.count_univ]; simp [ENNReal.inv_mul_cancel]⟩
  show IsProbabilityMeasure ((piZ 𝐘 (P.τ * P.μ) κ 18 1 (gtF D ε) J Z.1).prod _)
  infer_instance
end
end FH.PA
#print axioms FH.PA.F0
#print axioms FH.PA.f0_le
#print axioms FH.PA.f0_diff
#print axioms FH.PA.F0_prob
