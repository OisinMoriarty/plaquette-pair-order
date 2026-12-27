/-
FH.U_C11: Theorem C.11 joined to the types of Parts F and G. ONE named statement for the reference prefix (`g = 0`, `y = 0`), `C11pre`; from it, `LC0`
(Theorem B.10(2), Lemma F.1) and `C10z` (Proposition C.10) at `g = 0`:
`c11at_of`, `c11D_of`, `a1at_of`: (A1) in the three forms that Parts G and J use; `c11tail_of`: (C21) with B.D5, "on cubes of side `s` the prefixes of `s`
and of `D` differ by at most 1/100", PROVED by summing (C17) over the stages between `J(s)` and `J(D)` (l. 564-566 of v22).
No axioms, no `sorry`.
-/
import FH.U_G17
import FH.U_G9
import FH.BR_Dom
import FH.T_Tail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED. Theorem C.11(a), (b) at `g = 0`, `y = 0` (l. 1235 of v22: "At `g = 0` this is implied by Theorem B.10 and Lemma F.1"): if (LC_i) holds for the
stages `i < J ≤ J(D)`, the prefix `Φ^{[J]}` has norm at most `ε₀` (A1), reads its support, has the periods and symmetries, and no term of empty support. -/
def C11pre (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (J : ℕ), 1 ≤ D →
  InI M F q D μ → J ≤ Jd F q D → (∀ i < J, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) → PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0)

/-! ## sums over supports -/
open Classical in
theorem inc_sum {β v : Finset Cell → ℝ} {B : ℝ} (h1 : ∀ X, |v X| ≤ β X)
    (h2 : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B)
    (T : Finset Cell) (p : Finset Cell → Prop) (hp : ∀ X, p X → v X ≠ 0 → ∃ z ∈ T, z ∈ X) :
    Summable (fun X => if p X then v X else 0) ∧ |∑' X, if p X then v X else 0| ≤ B * T.card := by
  have β0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (h1 X)
  have fin : ∀ S : Finset (Finset Cell), ∑ X ∈ S, |if p X then v X else 0| ≤ B * T.card := by
    intro S
    calc ∑ X ∈ S, |if p X then v X else 0| ≤ ∑ X ∈ S, ∑ z ∈ T, if z ∈ X then β X else 0 := by
          refine Finset.sum_le_sum fun X _ => ?_
          have nn : 0 ≤ ∑ z ∈ T, if z ∈ X then β X else 0 := Finset.sum_nonneg fun z _ => by split <;> simp [β0]
          by_cases hX : p X
          · rw [if_pos hX]
            by_cases h0 : v X = 0
            · rw [h0, abs_zero]; exact nn
            obtain ⟨z, hz, hzX⟩ := hp X hX h0
            refine (h1 X).trans ?_
            have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by dsimp only; split; exacts [β0 X, le_rfl]) hz
            simpa [hzX] using this
          · rw [if_neg hX, abs_zero]; exact nn
      _ = ∑ z ∈ T, ∑ X ∈ S.filter (fun X => z ∈ X), β X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ T, B := by
          refine Finset.sum_le_sum fun z _ => le_trans (Finset.sum_le_sum fun X _ => ?_) (h2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
          have : (1 : ℝ) ≤ (1 + (cdiam X : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (cdiam X)])
          nlinarith [β0 X]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have sm : Summable fun X => |if p X then v X else 0| := summable_of_sum_le (fun _ => abs_nonneg _) fin
  refine ⟨sm.of_abs, le_trans ?_ (Summable.tsum_le_of_sum_le sm fin)⟩
  have := norm_tsum_le_tsum_norm (f := fun X => if p X then v X else 0) (by simpa [Real.norm_eq_abs] using sm)
  simpa [Real.norm_eq_abs] using this

/-- number of cells of a cube of side `s ≥ 1` -/
theorem cube_cells {Q : Box} (hQ : Q.IsCube) (h1 : 1 ≤ Q.s) : ((BR.cellsOf Q).card : ℝ) ≤ 3 * (Q.s + 128) ^ 3 := by
  refine (BR.cells_card (by rw [hQ.2.2.2]; exact h1)).trans ?_
  have a := hQ.2.2.1; norm_num [b₀] at a
  have b := (abs_le.1 a).2
  have c : Q.vol = (Q.L1 : ℝ) ^ 2 * Q.s := by unfold Box.vol; rw [← hQ.2.1, hQ.2.2.2]; ring
  have d : (Q.L1 : ℝ) ^ 2 ≤ (Q.s + 128) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
  rw [c]
  have : (Q.L1 : ℝ) ^ 2 * Q.s ≤ (Q.s + 128) ^ 2 * (Q.s + 128) := mul_le_mul d (by linarith) (by linarith) (by positivity)
  nlinarith

/-- two potentials with (A1) whose difference has incidence at most `B` differ by `3B(s+128)³` at most on cubes of side `s` -/
theorem tail_of_inc {e B s : ℝ} {Φ Φ' : MPot} (h : PotOkM e Φ) (h' : PotOkM e Φ') {β : Finset Cell → ℝ} (hd : ∀ X x mk, |Φ' X x mk - Φ X x mk| ≤ β X)
    (hB : 0 ≤ B) (h2 : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B) (h1 : 1 ≤ s) :
    FH.T.TailLe Φ' Φ s (B * (3 * (s + 128) ^ 3)) := by
  classical
  intro Q ext m x hQ hs
  have card := cube_cells hQ (hs ▸ h1)
  rw [hs] at card
  have key : ∀ (p : Finset Cell → Prop) (y : History) (mk : Marks), (∀ X, p X → X ≠ ∅ → ∃ z ∈ BR.cellsOf Q, z ∈ X) →
      |(∑' X, if p X then Φ' X y mk else 0) - ∑' X, if p X then Φ X y mk else 0| ≤ B * (3 * (s + 128) ^ 3) := by
    intro p y mk hp
    obtain ⟨b1, n1, n2⟩ := h.norm
    obtain ⟨b2, n3, n4⟩ := h'.norm
    have s1 := (inc_sum (v := fun X => Φ' X y mk) (fun X => n3 X y mk) n4 (BR.cellsOf Q) p fun X hX h0 => hp X hX fun hh => h0 (by rw [hh]; exact h'.empty _ _)).1
    have s2 := (inc_sum (v := fun X => Φ X y mk) (fun X => n1 X y mk) n2 (BR.cellsOf Q) p fun X hX h0 => hp X hX fun hh => h0 (by rw [hh]; exact h.empty _ _)).1
    have s3 := (inc_sum (v := fun X => Φ' X y mk - Φ X y mk) (fun X => hd X y mk) h2 (BR.cellsOf Q) p
      fun X hX h0 => hp X hX fun hh => h0 (by show Φ' X y mk - Φ X y mk = 0; rw [hh, h.empty, h'.empty, sub_zero])).2
    rw [← s1.tsum_sub s2]
    have e : (fun X => (if p X then Φ' X y mk else 0) - if p X then Φ X y mk else 0) = fun X => if p X then Φ' X y mk - Φ X y mk else 0 := by
      funext X; split <;> simp
    rw [e]
    exact s3.trans (mul_le_mul_of_nonneg_left card hB)
  cases ext with
  | open_ => exact key _ x m fun X hX h0 => BR.inside_cell hX h0
  | cond h0 m0 => exact key _ _ _ fun X hX _ => BR.meets_cell hX

/-! ## the series of (C21) -/
theorem stage_term {C ν : ℝ} (hν : 0 < ν) : ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x, x0 ≤ x → |C| * x ^ (15 : ℝ) * Real.exp (-(x ^ ν)) ≤ Real.exp (-(x ^ ν / 2)) * x⁻¹ := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop (16 / ν) (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show 0 < (|C| + 1)⁻¹ by positivity)
  obtain ⟨y0, hy⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hν).eventually h).and (eventually_ge_atTop 1))
  refine ⟨max y0 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨a, x1⟩ := hy x ((le_max_left _ _).trans hx)
  have xp : 0 < x := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.rpow_mul xp.le, mul_div_cancel₀ _ hν.ne', inv_mul_eq_div, le_div_iff₀ (by positivity)] at a
  have e1 : Real.exp (-(x ^ ν)) = Real.exp (-(x ^ ν / 2)) * Real.exp (-(1 / 2 * x ^ ν)) := by rw [← Real.exp_add]; ring_nf
  have e2 : x ^ (15 : ℝ) = x ^ (16 : ℝ) * x⁻¹ := by rw [← Real.rpow_neg_one, ← Real.rpow_add xp]; norm_num
  have a' : |C| * x ^ (16 : ℝ) * Real.exp (-(1 / 2 * x ^ ν)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have : 0 ≤ x ^ (16 : ℝ) := by positivity
    nlinarith
  rw [e1, e2]
  calc _ = (|C| * x ^ (16 : ℝ) * Real.exp (-(1 / 2 * x ^ ν))) * (Real.exp (-(x ^ ν / 2)) * x⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) a'

/-- the sum over the stages with `R ≥ (log(2+s))^M` times the number of cells is small for large `s` -/
theorem stage_sum {C ν ρ a : ℝ} (hν : 0 < ν) (hρ : 1 < ρ) (ha : 2 ≤ a * ν) : ∃ S0 : ℝ, 1 ≤ S0 ∧ ∀ s, S0 ≤ s → ∀ r, Real.log (2 + s) ^ a ≤ r → ∀ n : ℕ,
    (∑ k ∈ Finset.range n, |C| * (r * ρ ^ k) ^ (15 : ℝ) * Real.exp (-((r * ρ ^ k) ^ ν))) * (3 * (s + 128) ^ 3) ≤ 1 / 100 := by
  obtain ⟨x0, x1, hx⟩ := stage_term (C := C) hν
  have a0 : 0 < a := by by_contra h; nlinarith
  set G := (1 - ρ⁻¹)⁻¹ with hG
  have ρi : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < ρ⁻¹ := by positivity
  have G0 : 0 < G := inv_pos.2 (by linarith)
  have l1 := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id))
  obtain ⟨S1, h1⟩ := eventually_atTop.1 ((((tendsto_rpow_atTop a0).comp l1).eventually_ge_atTop x0).and (l1.eventually_ge_atTop 8))
  refine ⟨max S1 (max 1 (G * 3 * 64 ^ 3 * 100)), (le_max_left _ _).trans (le_max_right _ _), fun s hs r hr n => ?_⟩
  obtain ⟨b1, b2⟩ := h1 s ((le_max_left _ _).trans hs)
  simp only [Function.comp, id] at b1 b2
  have s1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have s2 : G * 3 * 64 ^ 3 * 100 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  set l := Real.log (2 + s) with hl
  have rx : x0 ≤ r := b1.trans hr
  have r0 : 0 < r := by linarith
  have r1 : 1 ≤ r := by linarith
  -- `e^{-r^ν/2} ≤ (2+s)^{-4}`
  have e1 : Real.exp (-(r ^ ν / 2)) ≤ ((2 + s) ^ 4)⁻¹ := by
    have c1 : l ^ 2 ≤ r ^ ν := by
      calc l ^ 2 = l ^ (2 : ℝ) := (Real.rpow_two l).symm
        _ ≤ l ^ (a * ν) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
        _ = (l ^ a) ^ ν := Real.rpow_mul (by linarith) _ _
        _ ≤ r ^ ν := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hr hν.le
    have c2 : Real.exp (4 * l) = (2 + s) ^ 4 := by
      rw [mul_comm, Real.exp_mul, hl, Real.exp_log (by linarith)]; exact_mod_cast Real.rpow_natCast (2 + s) 4
    rw [← c2, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have term : ∀ k ∈ Finset.range n, |C| * (r * ρ ^ k) ^ (15 : ℝ) * Real.exp (-((r * ρ ^ k) ^ ν)) ≤ Real.exp (-(r ^ ν / 2)) * ρ⁻¹ ^ k := by
    intro k _
    have p1 : 1 ≤ ρ ^ k := one_le_pow₀ hρ.le
    have p2 : r ≤ r * ρ ^ k := le_mul_of_one_le_right r0.le p1
    refine (hx _ (rx.trans p2)).trans (mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (by positivity) (Real.exp_pos _).le)
    · have := Real.rpow_le_rpow r0.le p2 hν.le; linarith
    · rw [mul_inv, inv_pow]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ r1)
  have geo : ∑ k ∈ Finset.range n, ρ⁻¹ ^ k ≤ G := by
    rw [hG, ← tsum_geometric_of_lt_one ρ0.le ρi]
    exact (summable_geometric_of_lt_one ρ0.le ρi).sum_le_tsum _ fun _ _ => by positivity
  have tot : (∑ k ∈ Finset.range n, |C| * (r * ρ ^ k) ^ (15 : ℝ) * Real.exp (-((r * ρ ^ k) ^ ν))) ≤ ((2 + s) ^ 4)⁻¹ * G := by
    refine (Finset.sum_le_sum term).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul e1 geo (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have c3 : (s + 128) ^ 3 ≤ (64 * (2 + s)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc _ ≤ ((2 + s) ^ 4)⁻¹ * G * (3 * (64 * (2 + s)) ^ 3) := mul_le_mul tot (by linarith) (by positivity) (by positivity)
    _ = G * 3 * 64 ^ 3 / (2 + s) := by field_simp
    _ ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-! ## (A1) and (LC_i) for the reference prefix -/
theorem lc_all {Clow : ℝ} {s₀ : ℝ} {t : Thr}
    (h0 : ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ), 1 ≤ d → InI M F q d μ → i < Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow)
    (hq : q.Ok F t) {μ m D : ℝ} (hD : 1 ≤ D) (hμ : InI M F q D μ) (hi : Inp rk M F q s₀ μ m (2 * Real.log (2 + D) ^ F.M)) :
    ∀ i < Jd F q D, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow := fun i hi' =>
  h0 q hq μ m D i hD hμ hi' (hi.mono (by linarith [Rj_lt hi']))

/-- (A1) for the prefix at the real side `D ≥ 1`, from local inputs up to `2(log(2+D))^M` -/
theorem a1core (h0 : LC0 rk M) (hc : C11pre rk M) : ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D, 1 ≤ D →
    InI M F q D μ → Inp rk M F q s₀ μ m (2 * Real.log (2 + D) ^ F.M) → PotOkM q.ε₀ (Pref M F q μ D) := by
  obtain ⟨C, hC, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨t2, hc⟩ := hc C hC F hF hτ
  exact ⟨t1.sup t2, fun q hq μ m D hD hμ hi => hc q hq.right μ m D _ hD hμ le_rfl (lc_all h0 hq.left hD hμ hi)⟩

theorem c11at_of (h0 : LC0 rk M) (hc : C11pre rk M) : C11at rk M := by
  intro F hF hτ s₀
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d1, hd⟩ := log_small F.M
  exact ⟨t, fun q => ⟨max d1 1, fun ε he R hR μ m hμ _ hi => h _ he μ m R ((le_max_right _ _).trans hR) hμ (hi.mono (hd R ((le_max_left _ _).trans hR)))⟩⟩

theorem c11D_of (hM : M.Ok) (h0 : LC0 rk M) (hc : C11pre rk M) : C11D rk M := by
  intro F hF hτ s₀
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d1, hd⟩ := log_small F.M
  refine ⟨t, max d1 1, fun q D hD hp μ m hμ hs => ?_⟩
  have D1 : 1 ≤ D := (le_max_right _ _).trans hD
  refine h q hp.1 μ m D D1 hμ ⟨fun s s1 s2 => ?_, hp.2.2 D μ m D1 hμ hs⟩
  have a := hd D ((le_max_left _ _).trans hD)
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have s0 : 0 < s := by have := hp.1.Df.2; linarith
  exact hp.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hp.1.e0.1 s0 (by linarith) hμ) hs

theorem a1at_of (h0 : LC0 rk M) (hc : C11pre rk M) : A1at rk M := by
  intro F hF hτ s₀ CK hCK
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d2, hd⟩ := big_ev hF.ok hCK one_pos 0
  refine ⟨t, max d2 1, fun q hq μ m d J hd' H => ?_⟩
  exact h q hq μ m d (by exact_mod_cast (le_max_right _ _).trans hd') H.2.1 (H.2.2.2.mono (hd d ((le_max_left _ _).trans hd')).lg)

/-! ## the tail -/
theorem Rj_mem (hF : F.Ok) (hR : 0 < q.R₀) (D : ℝ) : Real.log (2 + D) ^ F.M < Rj F q (Jd F q D) := by
  refine Nat.sInf_mem (s := {j | Real.log (2 + D) ^ F.M < Rj F q j}) ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log (2 + D) ^ F.M / q.R₀) hF.s.2.1
  exact ⟨n, by have := (div_lt_iff₀ hR).1 hn; show _ < q.R₀ * F.rh ^ n; linarith⟩
theorem Jd_mono (hF : F.Ok) (hR : 0 < q.R₀) {s D : ℝ} (h0 : 0 ≤ s) (h : s ≤ D) : Jd F q s ≤ Jd F q D := by
  have M0 : 0 ≤ F.M := by have := hF.s; nlinarith [this.1, this.2.2.2.1]
  exact Nat.sInf_le (lt_of_le_of_lt (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith)) M0) (Rj_mem hF hR D))

/-- Theorem C.11 at `D` with (C21) and B.D5, in the form of FH.T_F19 (`C11tail`), for the repaired local inputs -/
def C11tail (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ L0 : ℝ, ∀ q : Par,
  ∀ ε D μ m, L0 ≤ D → InI M F q D μ → Sub M ε μ m → SPr rk M F { q with ε := ε } t s₀ μ m D →
    PotOkM q.ε₀ (Pref M F { q with ε := ε } μ D) ∧ ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D →
      FH.T.TailLe (Pref M F { q with ε := ε } μ D) (Pref M F { q with ε := ε } μ s) s (1 / 100)

/-- the same with all sides `s ∈ [D_f/2, D]`: used at `(1-Ad)D` in F.20 -/
def C11tl (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ L0 : ℝ, ∀ q : Par,
  ∀ ε D μ m, L0 ≤ D → InI M F q D μ → Sub M ε μ m → SPr rk M F { q with ε := ε } t s₀ μ m D →
    PotOkM q.ε₀ (Pref M F { q with ε := ε } μ D) ∧ ∀ s, 1 / 2 * q.Df ≤ s → s ≤ D →
      FH.T.TailLe (Pref M F { q with ε := ε } μ D) (Pref M F { q with ε := ε } μ s) s (1 / 100)
theorem C11tl.tail {rk : RankRule} {M : Model} (h : C11tl rk M) : C11tail rk M := fun F hF hτ s₀ => by
  obtain ⟨t, L0, h⟩ := h F hF hτ s₀
  refine ⟨t, max L0 0, fun q ε D μ m a b c d => ?_⟩
  obtain ⟨x, y⟩ := h q ε D μ m ((le_max_left _ _).trans a) b c d
  have D0 : 0 ≤ D := (le_max_right _ _).trans a
  have g := hF.x.gap.1
  have e := d.1.Df.2
  exact ⟨x, fun s h1 h2 => y s (by change 1 ≤ q.Df at e; linarith) (by nlinarith)⟩

omit [Item3] in
theorem _root_.FH.T.TailLe.trans {Φ Φ' Φ'' : FH.MPot} {s a b : ℝ} (h : FH.T.TailLe Φ Φ' s a) (h' : FH.T.TailLe Φ' Φ'' s b) : FH.T.TailLe Φ Φ'' s (a + b) :=
  fun Q e m x h1 h2 => (abs_sub_le _ _ _).trans (add_le_add (h Q e m x h1 h2) (h' Q e m x h1 h2))

/-- **The tail of B.D5, proved** from (C17) at `g = 0` -/
theorem c11tl_of (h0 : LC0 rk M) (h10 : C10z rk M) (hc : C11pre rk M) : C11tl rk M := by
  obtain ⟨Cl, hCl, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C17c, t2, h10⟩ := h10 Cl hCl F hF hτ
  obtain ⟨t3, hc⟩ := hc Cl hCl F hF hτ
  obtain ⟨d1, hd⟩ := log_small F.M
  obtain ⟨S0, S1, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨((t1.sup t2).sup t3).sup ⟨2 * S0, fun _ _ _ _ => 0, 1, one_pos⟩, max d1 1, fun q ε D μ m hD hμ _ hp => ?_⟩
  obtain ⟨hq, hin⟩ := hp
  have D1 : 1 ≤ D := (le_max_right _ _).trans hD
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have g0 := hF.x.gap.1
  have lc := lc_all h0 hq.left.left.left D1 hμ (hin.mono (by have := hd D ((le_max_left _ _).trans hD); nlinarith))
  have R0 : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have pot : ∀ J ≤ Jd F { q with ε := ε } D, PotOkM q.ε₀ (M.pref F { q with ε := ε } μ J Fld.zero 0) := fun J hJ =>
    hc _ hq.left.right μ m D J D1 hμ hJ fun i hi => lc i (hi.trans_le hJ)
  refine ⟨pot _ le_rfl, fun s s1 s2 => ?_⟩
  have sS : S0 ≤ s := by have a : 2 * S0 ≤ q.Df := hq.right.Df.1; linarith
  have sp : 1 ≤ s := S1.trans sS
  have sD : s ≤ D := s2
  have J12 := Jd_mono (q := { q with ε := ε }) hF.ok R0 (by linarith) sD
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le J12
  set j0 := Jd F { q with ε := ε } s with hj0
  have Re : ∀ k, Rj F { q with ε := ε } (j0 + k) = Rj F { q with ε := ε } j0 * F.rh ^ k := fun k => by unfold Rj; rw [pow_add]; ring
  have Rp : ∀ j, 0 < Rj F { q with ε := ε } j := fun j => mul_pos R0 (pow_pos (by linarith [hF.s.2.1]) _)
  have step : ∀ k ≤ n, FH.T.TailLe (M.pref F { q with ε := ε } μ (j0 + k) Fld.zero 0) (M.pref F { q with ε := ε } μ j0 Fld.zero 0) s
      ((∑ i ∈ Finset.range k, |C17c| * (Rj F { q with ε := ε } j0 * F.rh ^ i) ^ (15 : ℝ) * Real.exp (-((Rj F { q with ε := ε } j0 * F.rh ^ i) ^ F.νt))) * (3 * (s + 128) ^ 3)) := by
    intro k
    induction k with
    | zero => intro _; simpa using FH.T.TailLe.refl _ s
    | succ k ih =>
      intro hk
      obtain ⟨β, b1, b2⟩ := h10 _ hq.left.left.right μ m D (j0 + k) 0 hμ le_rfl zero_le_one fun i hi => lc i (by omega)
      have rj := Rp j0
      have rh := lt_trans one_pos hF.s.2.1
      have nn : 0 ≤ |C17c| * (Rj F { q with ε := ε } j0 * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((Rj F { q with ε := ε } j0 * F.rh ^ k) ^ F.νt)) := by positivity
      have T := tail_of_inc (B := |C17c| * (Rj F { q with ε := ε } j0 * F.rh ^ k) ^ (15 : ℝ) * Real.exp (-((Rj F { q with ε := ε } j0 * F.rh ^ k) ^ F.νt)))
        (pot (j0 + k) (by omega)) (pot (j0 + k + 1) (by omega)) b1 nn
        (fun z S h => (b2 z S h).trans (by
          rw [Re k]; gcongr; exact le_abs_self _)) sp
      rw [Finset.sum_range_succ, add_mul, add_comm (Finset.sum _ _ * _)]
      exact T.trans (ih (by omega))
  have := step n le_rfl
  rw [← hn, hj0] at this
  exact FH.T.TailLe.mono this (hS s sS _ (Rj_mem (q := { q with ε := ε }) hF R0 s).le n)

end FHGR.U
#print axioms FHGR.U.c11at_of
#print axioms FHGR.U.c11D_of
#print axioms FHGR.U.a1at_of
#print axioms FHGR.U.c11tl_of
