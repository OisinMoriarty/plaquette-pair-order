/-
FH.DR_Sat2: second reading of Part D: explicit fixed data (`Params`, `DConst`) with (D1), the exponent list and the standing conventions; an
explicit palette that fits the grain and has `N` slots; an explicit `Run` with S-prior for every choice of the four assertions, with regular,
admitted and class-`𝒜` walls on it and fluxes converging to 0. Consequence recorded: with `D_f = D` the clause "for all sides in
`[(3/2)D_f, (1-c_gap)D]`" of S-prior is empty, so `SPrior_D` alone never implies any of F, P, F.1, C.11. No axioms, no `sorry`.
-/
import FH.DR_Sat
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH Letter FH.Fin

/-! ## A palette -/

/-- the word: `|N - |R||` blanks away from a corner, one `s` at the corner for odd parity, `c` elsewhere -/
theorem word_exists (R : Finset Site) (z : Site) (hz : z ∈ R) (h1 : (z.1 + 1, z.2) ∈ R) (h2 : (z.1 + 2, z.2) ∈ R) (N : ℤ) (π : ZMod 2)
    (hN : |(N : ℝ) - R.card| ≤ R.card / 2) (hc : 2 ≤ R.card) : ∃ w : Word, count R w = N ∧ parity R w = π ∧ Mobile R w := by
  have hN' : 2 * |N - R.card| ≤ R.card := by
    have : (2 : ℝ) * |(N : ℝ) - R.card| ≤ R.card := by linarith
    exact_mod_cast this
  have hcard : (R.erase z).card = R.card - 1 := Finset.card_erase_of_mem hz
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := R.erase z) (n := (N - R.card).natAbs)
    (by rw [Int.abs_eq_natAbs] at hN'; omega)
  have hzA : z ∉ A := fun h => Finset.notMem_erase z R (hA h)
  have hAR : A ⊆ R := hA.trans (Finset.erase_subset _ _)
  let bl : Letter := if 0 ≤ N - R.card then .d else .e
  let w : Word := fun x => if x ∈ A then bl else if x = z ∧ π = 1 then .s else .c
  have hbl : bl.n - 1 = if 0 ≤ N - R.card then 1 else -1 := by simp only [bl]; split <;> rfl
  have hblp : bl.par = 0 := by simp only [bl]; split <;> rfl
  have hblb : bl.blank = true := by simp only [bl]; split <;> rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · have e : ∀ x, (w x).n = 1 + if x ∈ A then bl.n - 1 else 0 := by
      intro x; simp only [w]; split_ifs <;> simp [n]
    unfold count
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hAR, hAc, hbl]
    split_ifs with h <;> omega
  · have e : ∀ x, (w x).par = if x = z then π else 0 := by
      intro x
      have hπ : π = 0 ∨ π = 1 := by revert π; decide
      by_cases hx : x = z
      · subst hx; rcases hπ with rfl | rfl <;> simp [w, hzA, par]
      · simp only [w, hx, false_and, if_false]; split_ifs <;> first | exact hblp | simp [par]
    unfold parity
    simp only [e, Finset.sum_ite_eq', hz, if_true]
  · by_cases hA0 : A = ∅
    · refine Or.inr ⟨_, h1, _, h2, by simp [adjacent], ?_, ?_⟩
      · have : (z.1 + 1, z.2) ≠ z := by simp [Prod.ext_iff]
        simp [w, hA0, this, single]
      · have a1 : (z.1 + 1, z.2) ≠ z := by simp [Prod.ext_iff]
        have a2 : (z.1 + 2, z.2) ≠ z := by simp [Prod.ext_iff]
        simp [w, hA0, a1, a2]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hA0
      exact Or.inl ⟨x, hAR hx, by simp [w, hx, hblb]⟩

open Classical in
/-- `N` slots of length and gap `g` -/
def mkPal (N : ℕ) (g : ℝ) (hg : 0 < g) : Palette where
  N := N
  lo k := g + 2 * g * k
  len := g
  gap := g
  hlen := hg
  hgap := hg
  first := by simp
  step k := by push_cast; linarith
  tw R M π := if h : ∃ w : Word, count R w = M ∧ parity R w = π ∧ Mobile R w then h.choose else fun _ => .c
  tw_ok z L1 L2 M π h1 h2 := by
    intro R hN
    have hex : ∃ w : Word, count R w = M ∧ parity R w = π ∧ Mobile R w := by
      have hm : ∀ i : ℤ, 0 ≤ i → i < 16 → (z.1 + i, z.2) ∈ R := by
        intro i h0 h3; simp only [R, Finset.mem_product, Finset.mem_Ico]; omega
      have h0 : z ∈ R := by simpa using hm 0 le_rfl (by norm_num)
      refine word_exists R z h0 (hm 1 (by norm_num) (by norm_num)) (hm 2 (by norm_num) (by norm_num)) M π hN ?_
      refine Finset.one_lt_card.2 ⟨_, h0, _, hm 1 (by norm_num) (by norm_num), by simp [Prod.ext_iff]⟩
    rw [dif_pos hex]
    exact hex.choose_spec

/-- palettes with any number of slots fit any grain `𝖡 ≥ 1` -/
theorem mkPal_fits (N B : ℕ) (hB : 1 ≤ B) : (mkPal N (1 / (4 * (N + 1))) (by positivity)).Fits B := by
  unfold Palette.Fits mkPal
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hN : (0 : ℝ) ≤ N := by positivity
  have : 1 / (4 * ((N : ℝ) + 1)) + 2 * (1 / (4 * (N + 1))) * N ≤ 1 / 2 := by
    rw [← sub_nonneg]
    have : 1 / 2 - (1 / (4 * ((N : ℝ) + 1)) + 2 * (1 / (4 * (N + 1))) * N) = 1 / (4 * (N + 1)) := by field_simp; ring
    rw [this]; positivity
  simp only; linarith

/-! ## Fixed data and states -/

/-- `γ = 1/4, θ₁ = 1/10, p₁ = 1/2, σ = 1/1000, ζ = 9/10, h₀ = 1/400, 𝖡 = 2^{13}` -/
def exP (τ p : ℝ) (hτ : 0 < τ) : Params where
  τ := τ
  μ := 0
  ν := 1
  p := p
  γ := 1 / 4
  σ := 1 / 1000
  ζ := 9 / 10
  θ₁ := 1 / 10
  p₁ := 1 / 2
  ε₀ := 0
  h₀ := 1 / 400
  C₀ := 1
  B := 256 * 2 ^ 5
  K := 2
  hτ := hτ
def exC (Mp : ℝ) : DConst := ⟨1, 1, 6, 256, 33792, 1 / 4, 1, Mp, 10, 16⟩

theorem exS_ok (τ p Mp : ℝ) (hτ : 0 < τ) (hp : |p| ≤ Mp) (Df Lam r₀ : ℝ) :
    StateOk (exP τ 0 hτ) (exC Mp) ⟨exP τ p hτ, fun _ _ => 0, Df, Lam, r₀⟩ where
  same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exp := by constructor <;> norm_num [exP, Params.ξ₁]
  d1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨5, rfl⟩, ?_, ?_, ?_⟩ <;> norm_num [exP, exC, b₀]
  pot := potOk_zero rfl
  supp := supp_zero rfl
  mu := by norm_num [exP, exC]
  nu := by norm_num [exP, exC]
  pr := hp
  eps := le_rfl

/-! ## A run from any admissible fixed data -/

variable {P₀ : Params} {c : DConst} {S : State} (A : PriorPreds)

/-- the pure state with `D_f = D`, `Λ = D⁴`, `r₀ = e^{2Λ²}` and pressure datum `p` -/
def runS (S : State) (p D : ℝ) : State := ⟨{ pureP S.P with p := p }, fun _ _ => 0, D, D ^ 4, Real.exp (2 * (D ^ 4) ^ 2)⟩

theorem runS_ok (h : StateOk P₀ c S) {p : ℝ} (hp : |p| ≤ c.Mp) (D : ℝ) : StateOk P₀ c (runS S p D) := by
  have h' := pure_ok h
  exact ⟨⟨h'.same.τ, h'.same.γ, h'.same.σ, h'.same.ζ, h'.same.θ₁, h'.same.p₁, h'.same.h₀, h'.same.C₀, h'.same.B, h'.same.K⟩,
    ⟨h'.exp.σpos, h'.exp.θpos, h'.exp.θγ, h'.exp.γhalf, h'.exp.p1pos, h'.exp.p1lt, h'.exp.ζlt, h'.exp.s1, h'.exp.s2, h'.exp.s3,
      h'.exp.s4, h'.exp.s5, h'.exp.pγ, h'.exp.d17a, h'.exp.d17b⟩,
    ⟨h'.d1.h0pos, h'.d1.C0pos, h'.d1.hspos, h'.d1.Cra1, h'.d1.Cgen6, h'.d1.h0le, h'.d1.nu, h'.d1.hh, h'.d1.hB, h'.d1.cB,
      h'.d1.BcP, h'.d1.cPb, h'.d1.Bdy, h'.d1.k0, h'.d1.gap, h'.d1.sep⟩, potOk_zero rfl, supp_zero rfl, h'.mu, h'.nu, hp, le_rfl⟩

/-- **S-prior holds with an empty range of sides**, for all four assertions, even false ones. -/
theorem runS_prior (hc : 0 < c.cgap) (p : ℝ) {D : ℝ} (hD : 1 ≤ D) : SPrior_D A c (runS S p D) D where
  sides s h1 h2 := by
    exfalso
    have h1 : 3 / 2 * D ≤ s := h1
    nlinarith
  df := hD
  lam := le_rfl
  r0 := le_rfl
  e0 := (Real.exp_pos _).le
  e1 := by simp [runS, pureP]

/-- a run at the sides `𝖡·2^n` -/
def exRun (h : StateOk P₀ c S) {p : ℝ} (hp : |p| ≤ c.Mp) : Run A P₀ c where
  S n := runS S p ((S.P.B * 2 ^ n : ℕ) : ℝ)
  D n := ((S.P.B * 2 ^ n : ℕ) : ℝ)
  ok n := runS_ok h hp _
  prior n := by
    obtain ⟨i, hi⟩ := h.d1.Bdy
    refine runS_prior A h.d1.gap.1 p ?_
    have : 1 ≤ S.P.B * 2 ^ n := Nat.mul_pos (by rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)) (by positivity)
    exact_mod_cast this
  one n := by
    obtain ⟨i, hi⟩ := h.d1.Bdy
    have : 1 ≤ S.P.B * 2 ^ n := Nat.mul_pos (by rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)) (by positivity)
    exact_mod_cast this
  top := by
    obtain ⟨i, hi⟩ := h.d1.Bdy
    have hB : (0 : ℝ) < S.P.B := by exact_mod_cast (show 0 < S.P.B by rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity))
    push_cast
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hB

theorem grain512 (h : StateOk P₀ c S) : 256 ∣ S.P.B ∧ 512 ≤ S.P.B := by
  obtain ⟨i, hi⟩ := h.d1.Bdy
  have h1 := h.d1.BcP
  have h2 := h.d1.cPb
  refine ⟨⟨2 ^ i, hi⟩, ?_⟩
  have h3 : (b₀ : ℝ) = 256 := by norm_num [b₀]
  have : (512 : ℝ) ≤ S.P.B := by rw [h3] at h2; linarith
  exact_mod_cast this

/-- **All wall hypotheses of D.14, D.17″ (at zero field), D.17, D.19, D.20 hold together** on `exRun`: cubes, regular data with anchors 0,
admission at every price, the class `𝒜(A₅)`, and normalised fluxes tending to `ℓ = 0`. -/
theorem run_walls (Pal : Palette) (h : StateOk P₀ c S) {p : ℝ} (hp : |p| ≤ c.Mp) {A₅ : ℝ} (hA : 0 ≤ A₅) (Csep : ℝ) :
    ∃ (Q : ℕ → Box) (lam : ℕ → Record), ∀ n, (Q n).s = (exRun A h hp).D n ∧ (Q n).IsCube ∧
      Regular Pal ((exRun A h hp).S n).P (Q n) (lam n) 0 ∧ ClassA ((exRun A h hp).S n).P A₅ Csep (Q n) (lam n) ∧
      (∀ H, Admitted ((exRun A h hp).S n).P H (Q n) (lam n)) ∧ netCount (Q n) (lam n) = 0 ∧
      (∀ a : ℕ → ℝ, FluxConv (exRun A h hp) a Q lam 0) := by
  obtain ⟨h256, h512⟩ := grain512 h
  have hL : ∀ n, 0 < S.P.B * 2 ^ n := fun n => Nat.mul_pos (by omega) (by positivity)
  have hd : ∀ n, 256 ∣ S.P.B * 2 ^ n := fun n => h256.mul_right _
  have hBL : ∀ n, S.P.B ≤ S.P.B * 2 ^ n := fun n => Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨fun n => exBox _ (hL n), fun n => rec0 Pal (hL n) S.P.B, fun n => ⟨rfl, ⟨ex_lattice _ (hd n), rfl, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [exBox]; positivity
  · exact rec0_regular Pal (hL n) (P := (runS S p _).P) (hd n) h512 (hBL n) rfl
  · exact rec0_classA Pal (hL n) (P := (runS S p _).P) (hd n) h512 (hBL n) rfl h.d1.h0pos.le h.d1.C0pos.le hA Csep
  · exact fun H => rec0_admitted Pal (hL n) (P := (runS S p _).P) (hd n) h512 (hBL n) rfl h.d1.h0pos.le h.d1.C0pos.le H
  · exact (rec0_net Pal (hL n)).1
  · intro a T hT
    -- once the level of `T` is reached, the flux is zero
    have hlev : ∀ᶠ n in atTop, T.j ≤ lastLevel S.P.B ((S.P.B * 2 ^ n : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop T.j] with n hn
      have : lastLevel S.P.B ((S.P.B * 2 ^ n : ℕ) : ℝ) = n := by
        unfold lastLevel
        have hB : (S.P.B : ℝ) ≠ 0 := by have : S.P.B ≠ 0 := by omega
                                        exact_mod_cast this
        push_cast
        rw [mul_div_cancel_left₀ _ hB]
        have : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)
        rw [this, Nat.log_pow (by norm_num)]
      omega
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlev] with n hn
    have : flux (runS S p ((S.P.B * 2 ^ n : ℕ) : ℝ)).P (exBox _ (hL n)) (rec0 Pal (hL n) S.P.B) T = 0 :=
      rec0_flux Pal (hL n) (P := (runS S p ((S.P.B * 2 ^ n : ℕ) : ℝ)).P) (hd n) h512 (hBL n) rfl ⟨hn, hT.1, hT.2⟩
    change (0 : ℝ) = flux (runS S p ((S.P.B * 2 ^ n : ℕ) : ℝ)).P _ _ T / _
    rw [this, zero_div]
#print axioms mkPal_fits
#print axioms exS_ok
#print axioms run_walls
end FH.DR
