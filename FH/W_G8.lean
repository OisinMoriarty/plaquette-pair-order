/-
FH.W_G8: Theorem G.8 and the forms of Theorem C.11 used in Parts F and G, for `m ∈ ∂p_∞(μ)` (see FH.W_C10). The proofs are those of FH.U_G8, FH.U_C11 with that hypothesis carried along. No axioms, no `sorry`.
-/
import FH.W_C10
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
open FH hiding RankRule MPot Marks PotOkM
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- RESULT: `LC0` with `m ∈ ∂p_∞(μ)`: Theorem B.10(2) and Lemma F.1 at rate 0 -/
def LC0S (rk : RankRule) (M : Model) : Prop := ∃ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ), 1 ≤ d →
  InI M F q d μ → Sub M q.ε μ m → i < Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow
/-- RESULT: `Clear` with `m ∈ ∂p_∞(μ)`: the clearing in the proof of Theorem B.10 -/
def ClearS (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ Clow C' : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (j : ℕ) (g : ℝ),
  InI M F q d μ → Sub M q.ε μ m → G11 F d g → j < Jd F q d →
  (∀ i < j, LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧ LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow) → (∀ u, s₀ ≤ u → u ≤ 2 * Rj F q j → Loc7 rk M F q Clow C' μ m j Fld.zero g u) → LCa rk M F q μ m j g (q.Λ + 1) 1
theorem LC0.S (h : LC0 rk M) : LC0S rk M := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ s₀
  exact ⟨t, fun q hq μ m d i h1 h2 _ => h q hq μ m d i h1 h2⟩
/-- Theorem G.8 for `m ∈ ∂p_∞(μ)` -/
def G_8S (rk : RankRule) (M : Model) : Prop := ∃ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t →
  ∀ μ m (d : ℕ) (g : ℝ), InI M F q d μ → Sub M q.ε μ m → (G11 F d g ∨ g = 0) → Inp rk M F q s₀ μ m (2 * Real.log (2 + d) ^ F.M) →
  ∀ j < Jd F q d, LC rk M F q μ m j g (q.Λ + 1) 1 Clow
set_option maxHeartbeats 1000000 in
/-- **Theorem G.8** -/
theorem G8_of (h7 : G_7v rk M) (h10 : C10zS rk M) (h0 : LC0S rk M) (hc : ClearS rk M) : G_8S rk M := by
  obtain ⟨Cs, hCs, h7⟩ := h7
  obtain ⟨C0, hC0, h0⟩ := h0
  set Clow := max Cs C0 with hCl
  refine ⟨Clow, lt_max_of_lt_left hCs, fun F hF hτ s₀ => ?_⟩
  obtain ⟨C17c, t1, h10⟩ := h10 Clow (lt_max_of_lt_left hCs) F hF hτ
  obtain ⟨t2, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C', -, CK, -, t3, h7⟩ := h7 Clow (le_max_left _ _) F hF hτ s₀ C17c
  obtain ⟨d0, h7⟩ := h7 1 one_pos
  obtain ⟨t4, hc⟩ := hc F hF hτ s₀ Clow C'
  obtain ⟨d1, hd1⟩ := log_small F.M
  -- threshold on `R₀` that makes `d` large
  set K : ℝ := Real.log (2 + max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ)))) ^ F.M + 1 with hK
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ⟨0, fun Df _ _ _ => max (3 / 2 * Df) (max s₀ K), 1, one_pos⟩, fun q hq μ m d g hi hs hg hin => ?_⟩
  have q1 := hq.left.left.left; have q2 := hq.left.left.right; have q3 := hq.left.right.left; have q4 := hq.left.right.right
  have r := hq.right.R.2
  simp only [max_le_iff] at r
  obtain ⟨r1, r2, r3⟩ := r
  have Df := hq.Df.2
  have R0 : 0 ≤ q.R₀ := by linarith
  have big : ∀ j < Jd F q d, max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ))) < d := fun j hj => by
    by_contra h
    have a := (Rj_ge hF.ok R0 j).trans (Rj_lt hj)
    have M0 : 0 ≤ F.M := by have := hF.s; nlinarith [this.1, this.2.2.2.1]
    have b : Real.log (2 + d) ^ F.M ≤ Real.log (2 + max (max (d0 : ℝ) d1) (max 1 (2 ^ (1 / F.γ)))) ^ F.M :=
      Real.rpow_le_rpow (Real.log_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith)) (Real.log_le_log (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith) (by linarith [not_lt.1 h])) M0
    linarith
  have zero : ∀ i < Jd F q d, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow := fun i hj =>
    LC.mono (R0.trans (Rj_ge hF.ok R0 i)) (h0 q q2 μ m d i (((le_max_left _ _).trans (le_max_right _ _)).trans (big i hj).le) hi hs hj (hin.mono (by linarith [Rj_lt hj]))) (le_max_right _ _)
  rcases hg with hg | rfl
  swap
  · exact zero
  have g0 : 0 < g := lt_of_lt_of_le (Real.exp_pos _) hg.1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have B := big j hj
    simp only [max_lt_iff] at B
    obtain ⟨⟨B1, B2⟩, B3, B4⟩ := B
    have g1 : g ≤ 1 := by
      have γ0 := hF.gpos
      have a : (2 : ℝ) ≤ (d : ℝ) ^ F.γ := by
        have := Real.rpow_le_rpow (by positivity) B4.le γ0.le
        rwa [← Real.rpow_mul zero_le_two, one_div, inv_mul_cancel₀ γ0.ne', Real.rpow_one] at this
      have b : (d : ℝ) ^ (-F.γ) ≤ 2⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]; exact inv_anti₀ two_pos a
      linarith [hg.2]
    have J2 : 2 * Rj F q j ≤ d / 2 := by linarith [Rj_lt hj, hd1 d B2.le]
    have loc : ∀ u, s₀ ≤ u → u ≤ 2 * Rj F q j → Loc7 rk M F q Clow C' μ m j Fld.zero g u := fun u u1 u2 =>
      h7 q q3 μ m d g Fld.zero j u (by exact_mod_cast B1.le) hg (by rw [zero_nm]; positivity) hi hj.le u1 (u2.trans J2) (Or.inl u2)
        (fun i hij _ => ⟨ih i hij (hij.trans hj), zero i (hij.trans hj)⟩)
        (fun i hij _ => by
          have := h10 q q1 μ m d i g (by exact_mod_cast B3.le) hi hs g0.le g1 fun k hk => ih k (lt_of_le_of_lt hk hij) ((lt_of_le_of_lt hk hij).trans hj)
          exact ⟨this, this⟩)
        (hin.mono ((min_le_left _ _).trans (by linarith [Rj_lt hj])))
    have cl := hc q q4 μ m d j g hi hs hg hj (fun i hij => ⟨ih i hij (hij.trans hj), zero i (hij.trans hj)⟩) loc
    refine fun Q lam ext h1 h2 h3 h4 h5 h6 => ⟨cl Q lam ext h1 h2 h3 h4 h5 h6, ?_⟩
    have R := Rj_ge hF.ok R0 j
    have := (loc Q.s (by linarith) h3 Q lam ext h1 rfl ⟨h4, fun a ha hk => absurd (h5 a ha) (by rw [hk]; decide)⟩ h6).2.1.1 (by linarith)
    rwa [Zact_zero] at this

/-! ## (A1) and (LC_i) for the reference prefix -/
theorem lc_all {Clow : ℝ} {s₀ : ℝ} {t : Thr}
    (h0 : ∀ q : Par, q.Ok F t → ∀ μ m (d : ℝ) (i : ℕ), 1 ≤ d → InI M F q d μ → Sub M q.ε μ m → i < Jd F q d → Inp rk M F q s₀ μ m (2 * Rj F q i) → LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow)
    (hq : q.Ok F t) {μ m D : ℝ} (hD : 1 ≤ D) (hμ : InI M F q D μ) (hs : Sub M q.ε μ m) (hi : Inp rk M F q s₀ μ m (2 * Real.log (2 + D) ^ F.M)) :
    ∀ i < Jd F q D, LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow := fun i hi' =>
  h0 q hq μ m D i hD hμ hs hi' (hi.mono (by linarith [Rj_lt hi']))

/-- (A1) for the prefix at the real side `D ≥ 1`, from local inputs up to `2(log(2+D))^M` -/
theorem a1core (h0 : LC0S rk M) (hc : C11preS rk M) : ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D, 1 ≤ D →
    InI M F q D μ → Sub M q.ε μ m → Inp rk M F q s₀ μ m (2 * Real.log (2 + D) ^ F.M) → PotOkM q.ε₀ (Pref M F q μ D) := by
  obtain ⟨C, hC, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨t2, hc⟩ := hc C hC F hF hτ
  exact ⟨t1.sup t2, fun q hq μ m D hD hμ hs hi => hc q hq.right μ m D _ hD hμ hs le_rfl (lc_all h0 hq.left hD hμ hs hi)⟩

theorem c11at_of (h0 : LC0S rk M) (hc : C11preS rk M) : C11at rk M := by
  intro F hF hτ s₀
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d1, hd⟩ := log_small F.M
  exact ⟨t, fun q => ⟨max d1 1, fun ε he R hR μ m hμ hs hi => h _ he μ m R ((le_max_right _ _).trans hR) hμ hs (hi.mono (hd R ((le_max_left _ _).trans hR)))⟩⟩

theorem c11D_of (hM : M.Ok) (h0 : LC0S rk M) (hc : C11preS rk M) : C11D rk M := by
  intro F hF hτ s₀
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d1, hd⟩ := log_small F.M
  refine ⟨t, max d1 1, fun q D hD hp μ m hμ hs => ?_⟩
  have D1 : 1 ≤ D := (le_max_right _ _).trans hD
  refine h q hp.1 μ m D D1 hμ hs ⟨fun s s1 s2 => ?_, hp.2.2 D μ m D1 hμ hs⟩
  have a := hd D ((le_max_left _ _).trans hD)
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have s0 : 0 < s := by have := hp.1.Df.2; linarith
  exact hp.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hp.1.e0.1 s0 (by linarith) hμ) hs

theorem a1at_of (h0 : LC0S rk M) (hc : C11preS rk M) : A1at rk M := by
  intro F hF hτ s₀ CK hCK
  obtain ⟨t, h⟩ := a1core h0 hc F hF hτ s₀
  obtain ⟨d2, hd⟩ := big_ev hF.ok hCK one_pos 0
  refine ⟨t, max d2 1, fun q hq μ m d J hd' H => ?_⟩
  exact h q hq μ m d (by exact_mod_cast (le_max_right _ _).trans hd') H.2.1 H.2.2.1 (H.2.2.2.mono (hd d ((le_max_left _ _).trans hd')).lg)

/-- **The tail of B.D5, proved** from (C17) at `g = 0` -/
theorem c11tl_of (h0 : LC0S rk M) (h10 : C10zS rk M) (hc : C11preS rk M) : C11tl rk M := by
  obtain ⟨Cl, hCl, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C17c, t2, h10⟩ := h10 Cl hCl F hF hτ
  obtain ⟨t3, hc⟩ := hc Cl hCl F hF hτ
  obtain ⟨d1, hd⟩ := log_small F.M
  obtain ⟨S0, S1, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨((t1.sup t2).sup t3).sup ⟨2 * S0, fun _ _ _ _ => 0, 1, one_pos⟩, max d1 1, fun q ε D μ m hD hμ hsb hp => ?_⟩
  obtain ⟨hq, hin⟩ := hp
  have D1 : 1 ≤ D := (le_max_right _ _).trans hD
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have g0 := hF.x.gap.1
  have lc := lc_all h0 hq.left.left.left D1 hμ hsb (hin.mono (by have := hd D ((le_max_left _ _).trans hD); nlinarith))
  have R0 : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have pot : ∀ J ≤ Jd F { q with ε := ε } D, PotOkM q.ε₀ (M.pref F { q with ε := ε } μ J Fld.zero 0) := fun J hJ =>
    hc _ hq.left.right μ m D J D1 hμ hsb hJ fun i hi => lc i (hi.trans_le hJ)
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
      obtain ⟨β, b1, b2⟩ := h10 _ hq.left.left.right μ m D (j0 + k) 0 D1 hμ hsb le_rfl zero_le_one fun i hi => lc i (by omega)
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


#print axioms G8_of
#print axioms c11at_of
#print axioms c11D_of
#print axioms a1at_of
#print axioms c11tl_of
end FHGR.U.W
