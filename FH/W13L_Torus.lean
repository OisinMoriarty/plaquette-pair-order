/-
FH.W13L_Torus. The one-label estimates of FH.W13_Torus for the actual torus model in the localized norm Wt.loc of
FH.W13_LocWt. The density times are indexed by U x T; the probe condition LProbes is asked for each readout u alone, so that
no constant, threshold or allowance depends on the number of readouts.
-/
import FH.W13_Torus
import FH.W13_LocWt
import FH.W13L_Scalars
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys
open FH.B86A (liftA)
open FH.W13.Slot (vacant)

section affine
variable {α : Type} [Fintype α] [Wt α] {ι : Type*} [Fintype ι]

theorem affine_product (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ι → Jet α) :
    (∏ i, (Jet.base (a i) + X i)).nm ≤ Real.exp (∑ i, (X i).nm) := by
  rw [Real.exp_sum]
  refine (Jet.nm_prod _ _).trans (Finset.prod_le_prod (fun _ _ => Jet.nm_nn _) fun i _ => ?_)
  refine (Jet.nm_add _ _).trans ?_
  have h : (Jet.base (a i) : Jet α).nm ≤ 1 := by rw [Jet.nm_base]; exact ha i
  linarith [Real.add_one_le_exp (X i).nm]

theorem affine_bound {C : ℝ} (hC : 1 ≤ C) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (X : ι → Jet α) (V : Jet α)
    (hx : ∀ i, X i vacant = 0) (h0 : V vacant = 0) (ho : ∑ i, (X i).nm ≤ C) (hv : V.nm ≤ C) :
    ((∏ i, (Jet.base (a i) + X i)) * FH.C86Z.expJ V).nm ≤ 3 * Real.exp 1 * C^4 := by
  have hp := zero_lt_one.trans_le hC
  have hn := (inv_pos.mpr hp).le
  have hi : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hx' : ∑ i, (Jet.dilate C⁻¹ (X i)).nm ≤ 1 := by
    refine (Finset.sum_le_sum (fun i h => Jet.ndilate_upper hn hi (hx i))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ho hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hv' : (Jet.part (Jet.dilate C⁻¹ V)).nm ≤ 1 := by
    rw [← Jet.dilate_part]
    refine (Jet.ndilate_upper hn hi (Jet.part_vacant V)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Jet.nm_part V).trans hv) hn).trans_eq (inv_mul_cancel₀ hp.ne')
  have hb : ∀ z : ℂ, Jet.dilate C⁻¹ (Jet.base z : Jet α) = Jet.base z := by
    intro z
    ext u
    rw [Jet.dilate_cf, Jet.base_cf]
    split_ifs with h
    · subst h
      have : (Slot.supp (vacant : Slot α)).card = 0 := by rw [Finset.card_eq_zero]; exact Slot.supp_eq_empty.mpr rfl
      rw [this, pow_zero, one_mul]
    · simp
  have key : (Jet.dilate C⁻¹ ((∏ i, (Jet.base (a i) + X i)) * FH.C86Z.expJ V)).nm ≤ Real.exp 1 * 3 := by
    rw [Jet.exp_eq, map_mul, map_prod, Jet.dilate_exp]
    simp only [map_add, hb]
    refine (Jet.nm_mul _ _).trans (mul_le_mul ((affine_product a ha _).trans (Real.exp_le_exp.mpr hx')) ?_
      (Jet.nm_nn _) (Real.exp_pos _).le)
    have := Jet.nexp_small hv'
    rwa [Jet.dilate_vacant, h0, Complex.zero_re, Real.exp_zero, one_mul] at this
  have b := (Jet.ndilate_lower (inv_pos.mpr hp).le hi _).trans key
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hp _)] at b
  exact b.trans_eq (by ring)
end affine

/-- one readout of the family -/
def slice {J : ℕ} {U T : Type} (r : Readout J (U × T)) (u : U) : Readout J T where
  read t := r.read (u,t)
  congr t := r.congr (u,t)
  zero t := r.zero (u,t)
  add t := r.add (u,t)

attribute [local instance] Wt.loc

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E]
local notation "𝐘" => Ysy b ε hor d

variable (b ε hor d J) in
/-- the probe condition for each readout separately, with one constant -/
structure LProbes (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (B : ℝ) : Prop where
  one : 1 ≤ B
  each : ∀ u, Interface.Probes b ε hor d J (slice r u) ρ τ B

variable {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
theorem LProbes.ord (h : LProbes b ε hor d J r ρ τ B) (s a) : ∑ e, ‖ρ s a e‖ ≤ B := (h.each (Classical.arbitrary U)).ord s a
theorem LProbes.vert (h : LProbes b ε hor d J r ρ τ B) (s v) : ∑ e, ‖τ s v e‖ ≤ B * (1 + (v.1.deg : ℝ)) :=
  (h.each (Classical.arbitrary U)).vert s v

/-- the ordinary condition, with a constant that depends on the number of readouts: used for measurability only -/
theorem LProbes.full (h : LProbes b ε hor d J r ρ τ B) : Interface.Probes b ε hor d J r ρ τ (Fintype.card U * B) := by
  have b0 := zero_le_one.trans h.one
  have c1 : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos
  have c2 : B ≤ Fintype.card U * B := le_mul_of_one_le_left b0 c1
  have p := h.each (Classical.arbitrary U)
  refine ⟨h.one.trans c2,fun k I a hI hk => ?_,fun f h1 h2 t => (h.each t.1).readm f h1 h2 t.2,fun s a => (p.ord s a).trans c2,
    p.ordm,fun s v => (p.vert s v).trans (mul_le_mul_of_nonneg_right c2 (by positivity)),p.vertm⟩
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun u _ => (h.each u).read k I a hI hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

theorem nlin_exposure (f : Pl d → ℝ → ℝ) {C : ℝ} (h : ∀ u, ∑ x, rnorm (slice r u) (f x) ≤ C) :
    Jet.nm (linear (exposure (E := E) fun t x => r.read t (f x))) ≤ 4 * C := by
  refine loc_exposure (U := U) (T := T) (X := Pl d) _ fun u => ?_
  rw [Finset.sum_comm]
  exact h u

set_option maxHeartbeats 3000000 in
/-- **the weights clause for the actual kernel.** `3 σ ≤ 1` is needed: admission allows `s^(2+3σ)` half-actions. -/
theorem weights {κ C : ℝ} {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
    (hp : LProbes b ε hor d J r ρ τ B) (hσ : 3 * P.σ ≤ 1) (hd : 2 ≤ d) {Cv R : ℝ} (hCv : 0 ≤ Cv)
    (hcell : ∀ (a : (pmC d J P hor).Pt) (u : ℝ), 1 ≤ u → (((pmC d J P hor).B a u).card : ℝ) ≤ Cv * u^3) (hR : 1 ≤ R)
    (hC : FH.W13.Phys.cW Cv B ≤ C) :
    Weights C R KiB (Spn (famC (F0B b ε P hor d J κ 0))) (inside P hor d J r ρ 0) := by
  intro a Q hQ e had hpl hre G hG hdeep
  have hB := hp.one
  have hs1 : R ≤ Q.1.s := hQ.s1
  have hs2 : Q.1.s ≤ 2 * R := hQ.s2
  have s0 : 0 < Q.1.s := by linarith
  have hin : ∀ z ∈ G, 0 < dep Q.1 z.cell := by
    intro z hz
    have : Q.1.s / 6 ≤ dep Q.1 z.cell := (hdeep z hz).2
    linarith
  have hu : ((unB G).length : ℝ) ≤ (pmC d J P hor).kE G := Nat.cast_le.2 (spn_units hG)
  have hw : ((rcB Q.1 e).acts.length : ℝ) ≤ Q.1.s^3 := by
    have ha : Admitted P (FHG.Hof 0) Q.1 (rcB Q.1 e) := had.2.2
    have m := ha.2.2.2.1
    rw [test2, FH.H22.acts_count Q.2.1.1 (FH.Fin.feetOn_of_wf _ ha.1 (by rw [ha.2.1]; simp))] at m
    have h1 : 1 ≤ Q.1.s := hR.trans hs1
    calc
      _ ≤ Q.1.s ^ (2+3*P.σ) := by simpa [tol₀] using m
      _ ≤ Q.1.s ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = _ := by exact_mod_cast Real.rpow_natCast Q.1.s 3
  have hs3 : Q.1.s^3 ≤ 8 * R^3 := by
    calc
      _ ≤ (2*R)^3 := pow_le_pow_left₀ s0.le hs2 3
      _ = _ := by ring
  filter_upwards [C86B.on_kernel P hin e] with ω hω
  have total := fun u => proxy_total (r := slice r u) (by linarith) (hp.each u).read hd hω
  let X : Fin ω.1.1.1 → Jet (Coord (U × T) (Pl d) E) := fun i => linear (eventOnly (ordinary d J ρ Q.1 ω.1 i))
  let V : Jet (Coord (U × T) (Pl d) E) := linear (exposure fun t x => r.read t (C86B.proxy Q.1 J ω.1 x))
  have R3 : 0 ≤ R^3 := by positivity
  have k0 : (0:ℝ) ≤ KiB Q ω := by positivity
  have k1 : (0:ℝ) ≤ (pmC d J P hor).kE G := by positivity
  have z1 : ∀ f : Coord (U × T) (Pl d) E → ℂ, linear f vacant = 0 := fun f => zero_linear f
  refine ⟨ω.1.1.1,X,V,?_,z1 _,fun i => z1 _,?_,?_⟩
  · unfold inside pathJ Jet.bare
    dsimp only
    have e1 : (Jet.base 1 : Jet (Coord (U × T) (Pl d) E)) = 1 := map_one Jet.scalar
    have e2 : ∀ i, eventJ 1 (ordinary d J ρ Q.1 ω.1 i) (0 : Coord (U × T) (Pl d) E → ℂ) = 1 + X i := by
      intro i
      unfold eventJ
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [e1]
    have e3 : FH.C86Z.weight (exposure fun t x => r.read t (C86B.proxy Q.1 J ω.1 x)) (0 : Coord (U × T) (Pl d) E → ℂ) = expJ V := by
      unfold FH.C86Z.weight
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero]
      rw [e1, one_mul]
    rw [e1, one_mul, e3, mul_comm]
    rw [Jet.exp_eq]
    congr 1
    exact Finset.prod_congr rfl fun i _ => e2 i
  · have one : ∀ i, (X i).nm ≤ 4 * B * (if isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) then (1:ℝ) else 0) := by
      intro i
      refine (loc_event _).trans ?_
      by_cases hi : inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i)
      · unfold ordinary
        cases ha : ω.1.1.2.2 i with
        | inl v =>
          rw [ha] at hi
          have hv := hω.live i (by rw [ha]; exact hi)
          rw [ha] at hv
          have hpn : v.1.isPin = false := by
            by_contra h
            exact hv (am_pin' (Bool.eq_true_of_not_eq_false h))
          simp only [hi, if_true, isMv, hpn, Bool.not_false, and_self, mul_one]
          exact mul_le_mul_of_nonneg_left (hp.ord _ _) (by norm_num)
        | inr v =>
          have : ∀ e, ‖(if inA Q.1 J (ω.1.2 i,.inr v) then (0 : E → ℂ) else 0) e‖ = 0 := by
            intro e; split_ifs <;> simp
          simp only [this, Finset.sum_const_zero, mul_zero]
          split_ifs <;> linarith
      · have : ordinary d J ρ Q.1 ω.1 i = 0 := if_neg hi
        rw [this]
        simp [hi]
    have ke : (KiB Q ω : ℝ) = ∑ i, if isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i,ω.1.1.2.2 i) then (1:ℝ) else 0 := by
      unfold KiB
      rw [Finset.card_filter]; push_cast; rfl
    refine (Finset.sum_le_sum fun i _ => one i).trans ?_
    rw [← Finset.mul_sum, ← ke]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by linarith))
    have : 4 * B * 1 ≤ FH.W13.Phys.cW Cv B := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc
      _ = 4 * B * 1 * KiB Q ω := by ring
      _ ≤ FH.W13.Phys.cW Cv B * (1+R^3+KiB Q ω+(pmC d J P hor).kE G) :=
        mul_le_mul this (by linarith) k0 (by unfold FH.W13.Phys.cW; positivity)
  · refine (Jet.nm_part V).trans ((nlin_exposure _ total).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by linarith))
    have hc : ((cls' (d := d) (J := J) Q.1).card : ℝ) ≤ Cv * (8*R^3) := by
      refine (Nat.cast_le.2 (Finset.card_le_card hQ.sub)).trans ((hcell a (2*R) (by linarith)).trans (le_of_eq ?_))
      ring
    unfold FH.W13.Phys.cW
    rw [mul_assoc (4*B), ← mul_assoc 4 B]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have q1 := mul_nonneg hCv R3
    have q2 := mul_nonneg hCv k0
    have q3 := mul_nonneg hCv k1
    nlinarith

theorem path_mass {ι : Type*} [Fintype ι] {C : ℝ} (hC : 1 ≤ C) (z : ℂ) (f : U × T → Pl d → ℂ) (a : ι → ℂ)
    (g : ι → E → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) {Cf : ℝ} (hf : ∀ u, ∑ t, ∑ x, ‖f (u,t) x‖ ≤ Cf) (hf4 : 4 * Cf ≤ C) (hg : 4 * ∑ i, ∑ e, ‖g i e‖ ≤ C) :
    (pathJ (T := U × T) (X := Pl d) z f a g 0).nm ≤ ‖z‖ * (3 * Real.exp 1 * C^4) := by
  have h1 : (Jet.base 1 : Jet (Coord (U × T) (Pl d) E)) = 1 := map_one Jet.scalar
  have e : pathJ (T := U × T) (X := Pl d) z f a g 0 = Jet.base z *
      ((∏ i, (Jet.base (a i) + linear (eventOnly (T := U × T) (X := Pl d) (g i)))) * FH.C86Z.expJ (linear (exposure (E := E) f))) := by
    unfold pathJ FH.C86Z.weight eventJ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.exp_zero, h1, one_mul]
    rw [mul_comm (FH.C86Z.expJ _)]
  rw [e]
  refine (Jet.nm_mul _ _).trans ?_
  rw [Jet.nm_base]
  refine mul_le_mul_of_nonneg_left (affine_bound hC a ha _ _ (fun i => zero_linear _) (zero_linear _) ?_ ?_) (norm_nonneg _)
  · refine (Finset.sum_le_sum fun i _ => loc_event (U := U) (T := T) (X := Pl d) (g i)).trans ?_
    rw [← Finset.mul_sum]; exact hg
  · exact (loc_exposure f hf).trans hf4

set_option maxHeartbeats 3000000 in
theorem primary_mass (hD : D.Good) {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B κ : ℝ}
    (hp : LProbes b ε hor d J r ρ τ B) (a : (init b ε P hor d J κ).ι) (γ G θ s) :
    (((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s).nm ≤
      cJ B * (1 + kZ 18 1 J a.1 θ.1)^4 * ((init b ε P hor d J κ).lab a).A * Real.exp (-(κ * kZ 18 1 J a.1 θ.1)) := by
  have g0 : 0 ≤ D.g := by have t0 := hD.τpos; have as := FH.P.aStar_pos hD; unfold Local.g; positivity
  have hB := hp.one
  have hT := Tfail_nonneg (Y := 𝐘) (β := J*1) (by positivity) θ.1
  have hk : 18 * (dtot θ.1 : ℝ) + a.1.card ≤ kZ 18 1 J a.1 θ.1 := by
    unfold kZ
    have h1 := Int.le_ceil (18 * ((dtot θ.1 : ℝ) + Tfail (J*1) θ.1 / 1))
    have h2 : 0 ≤ Tfail (J*1) θ.1 / 1 := by positivity
    linarith
  have d0 : (0:ℝ) ≤ dtot θ.1 := Nat.cast_nonneg _
  have z0 : (0:ℝ) ≤ a.1.card := Nat.cast_nonneg _
  have A0 : 0 ≤ ((init b ε P hor d J κ).lab a).A := ENNReal.toReal_nonneg
  let F := ((init b ε P hor d J κ).lab a).f γ G θ s (turn 1)
  have eq : ((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s = pathJ (ι := Fin θ.1.1.1) F
    (fun t x => r.read t (C86B.failedQ b ε hor θ.1 x)) (fun i => FH.C86Z.Physical.factor b ε hor d 0 (θ.1.1.2.1 i)) (fun i => τ (θ.1.2 i) (θ.1.1.2.1 i)) 0 := rfl
  rw [eq]
  by_cases h0 : F = 0
  · rw [h0, path_zero, Jet.nm_zero]
    unfold cJ; positivity
  have h0' : (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) else 0) ≠ 0 := h0
  have hc : cfg b ε hor d J a.1 θ.1 := by
    by_contra h
    exact h0' (if_neg h)
  have hF : F = f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) := if_pos hc
  have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := by
    intro k e
    apply h0
    rw [hF]
    unfold f0 swF
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp
  have k0 : 0 ≤ kZ 18 1 J a.1 θ.1 := by linarith
  have big : 1 ≤ 96 * B * (1 + kZ 18 1 J a.1 θ.1) := by nlinarith
  refine (path_mass big F _ _ _ (fun i => ?_) (fun u => ?_) (Cf := B * (6 * a.1.card + 24 * dtot θ.1)) ?_ ?_).trans ?_
  · unfold FH.C86Z.Physical.factor; split_ifs <;> simp
  · rw [Finset.sum_comm]
    exact extra_total (r := slice r u) hD (by linarith) (hp.each u).read hc hn
  · nlinarith
  · have : ∑ i : Fin θ.1.1.1, ∑ e, ‖τ (θ.1.2 i) (θ.1.1.2.1 i) e‖ ≤ B * (2 * dtot θ.1) := by
      unfold dtot
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (hp.vert _ _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have h2 : 1 ≤ (θ.1.1.2.1 i).1.deg := (FH.PC.X_facts (D := D) (θ.1.1.2.1 i).1).2.2
      have h2 : (1:ℝ) ≤ (θ.1.1.2.1 i).1.deg := by exact_mod_cast h2
      change _ ≤ 2 * ((θ.1.1.2.1 i).1.deg : ℝ)
      linarith
    nlinarith
  · have hf := f0_unit (b := b) (ε := ε) (P := P) (hor := hor) (J := J) hD.τpos g0 (κ := κ) (Z := a.1) γ.1 θ.1
    rw [← hF] at hf
    refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans (le_of_eq ?_)
    change (GZ b ε P hor d J κ a.1).toReal * _ * _ = cJ B * _ * (GZ b ε P hor d J κ a.1).toReal * _
    unfold cJ
    ring

set_option maxHeartbeats 3000000 in
theorem primary_bound (hD : D.Good) {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B κ : ℝ}
    (hp : LProbes b ε hor d J r ρ τ B) (hκ : 1/2 ≤ κ) (a : (init b ε P hor d J κ).ι) :
    Bound κ (liftA (B0 B) ((init b ε P hor d J κ).lab a)).A ((primaryJ b ε P hor d J κ r τ 0).lab a) := by
  have hB := hp.one
  have hJ : 0 < cJ B := by unfold cJ; positivity
  have A0 : 0 ≤ ((init b ε P hor d J κ).lab a).A := ENNReal.toReal_nonneg
  refine ⟨mul_nonneg A0 (Real.exp_pos _).le, ae_of_all _ fun θ s _ γ G => ?_⟩
  haveI : IsEmpty ((init b ε P hor d J κ).lab a).nF := inferInstanceAs (IsEmpty Empty)
  have hi : ((init b ε P hor d J κ).lab a).ind γ G s = 1 := Finset.prod_of_isEmpty _
  rw [hi, mul_one]
  by_cases h0 : ((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s = 0
  · rw [h0, Jet.nm_zero]
    exact mul_nonneg (mul_nonneg A0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have h1 : (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) else 0) ≠ 0 := by
    intro h
    apply h0
    change pathJ (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) else 0) _ _ _ _ = _
    rw [h, path_zero]
  have hc : cfg b ε hor d J a.1 θ.1 := by
    by_contra h
    exact h1 (if_neg h)
  rw [if_pos hc] at h1
  have hn : ∀ k, sit b (FHG.tor d) ((θ.1.1.2.1 k).1.mat D ε hor) (θ.1.1.2.1 k).2.2 (θ.1.1.2.1 k).2.1 ≠ 0 := by
    intro k e
    apply h1
    unfold f0 swF
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [e, mul_zero, mul_zero])]; simp
  have hl : ((pmC d J P hor).kE (((init b ε P hor d J κ).lab a).marks θ) : ℝ) ≤ kZ 18 1 J a.1 θ.1 := by
    refine le_trans ?_ (heads_le hD b ε hor a.1 θ.1 (orient θ).2 hc hn)
    show (((((mkB b ε hor d J (orient θ)).filter fun z => z.cell ∈ SZr d J a.1).filter fun z => z.head = true).card : ℕ) : ℝ) ≤ _
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  exact FH.B86S.start_jet (Finset.card_pos.2 a.2.1) ((Nat.cast_nonneg _).trans hl) hl hκ hJ.le A0 le_rfl (le_max_left _ _)
    (by
      refine le_trans ?_ (Real.exp_le_exp.2 (le_max_right _ _))
      rw [Real.exp_log (by positivity)])
    (primary_mass hD hp a γ G θ s)

theorem primary_legal {κ : ℝ} {r : Readout J (U × T)} {τ : ℝ → (𝐘).V → E → ℂ} (a : (init b ε P hor d J κ).ι) :
    Legal (M := pmC d J P hor) (Spn (famC (F0B b ε P hor d J κ 0))) ((primaryJ b ε P hor d J κ r τ 0).lab a) := by
  intro γ G θ s h
  have hf : ((init b ε P hor d J κ).lab a).f γ G θ s (turn 1) ≠ 0 := by
    intro h0
    apply h
    rw [FH.W13.Phys.primary_split, h0]
    rw [show (Jet.base 0 : Jet (Coord (U × T) (Pl d) E)) = 0 from map_zero Jet.scalar, zero_mul]
  have k := FH.CN.spn_lokS (famC (F0B b ε P hor d J κ 0)) (fun a => inferInstanceAs (IsEmpty Empty)) a
  exact ⟨k.1 γ G θ s _ hf,k.2 γ G θ s _ hf⟩

/-- **the start of the recursion for the actual primary family** -/
theorem start (hD : D.Good) (e0 : 0 < ε) (hd : Even d) (h4 : 4 ≤ d) {κ : ℝ} (hκ : 1/2 ≤ κ)
    {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B : ℝ}
    (hp : LProbes b ε hor d J r ρ τ B) :
    Start (M := pmC d J P hor) (mGB d J) (Spn (famC (F0B b ε P hor d J κ 0))) agB κ (B0 B) (primaryJ b ε P hor d J κ r τ 0) :=
  ⟨primary_proj b ε P hor d J κ r τ, primary_reg hD e0 hd h4 (by linarith) hp.full, primary_legal, primary_bound hD hp hκ⟩

section thin
variable {α : Type} [Fintype α] [Wt α] {M : PM} {F : Fam M 0}

theorem inv_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {mG : MeasurableSpace (ML M)}
    {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {D : ℕ} {h : ℕ → ℝ} {j : ℕ}
    (i : Inv mG ok agree (CN.thin c A) R₀ D h W H j) : Inv mG ok agree c R₀ D h W H j := by
  have e := pack_thin W c A R₀ H j
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      PotReg mG agree q.2.pot ∧ Site q.2.pot (∑ i ∈ Finset.range j, siteV c R₀ D i (h i)) ∧
      (∀ a, LabReg mG agree (q.2.fam.lab a)) ∧ (∀ a, Legal ok (q.2.fam.lab a)) ∧
      ∀ a, Bound c.κ (FH.B86A.liftA (h j) (q.1.2.lab a)).A (q.2.fam.lab a) := by
    rintro q rfl
    exact ⟨i.pr,i.site,i.reg,i.legal,i.bound⟩
  obtain ⟨a,b,c,d,e⟩ := k _ e
  exact ⟨a,b,c,d,e⟩

theorem out_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {D : ℕ} {s : ℝ} {j : ℕ}
    (o : ∀ a : {a // Elig (2^j) ((stage (CN.thin c A) R₀ F j).2.lab a)},
      LabelOutput (c.Rj R₀ j) c.c₀ s D W (stageJ W (CN.thin c A) R₀ H j).pot ((stageJ W (CN.thin c A) R₀ H j).fam.lab a.1)) :
    ∀ a : {a // Elig (2^j) ((stage c R₀ F j).2.lab a)},
      LabelOutput (c.Rj R₀ j) c.c₀ s D W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a.1) := by
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      ∀ a : {a // Elig (2^j) (q.1.2.lab a)}, LabelOutput (c.Rj R₀ j) c.c₀ s D W q.2.pot (q.2.fam.lab a.1) := by
    rintro q rfl
    exact o
  exact k _ (pack_thin W c A R₀ H j)

theorem mom_thin {W : InnerJ α M} {c : Cst} (A : ℝ) {R₀ : ℝ} {H : FamJ α F} {N : ℕ}
    (o : PrefixMoments W (CN.thin c A) R₀ H N) : PrefixMoments W c R₀ H N := by
  intro j hj
  have k : ∀ q : (Σ s : Pot M × Fam M 0, StateJ α s), pack W (CN.thin c A) R₀ H j = q →
      StepMoments W q.2.pot q.2.fam (c.Rj R₀ j) (2^j) := by
    rintro q rfl
    exact o j hj
  exact k _ (pack_thin W c A R₀ H j)
end thin

/-- everything the recursion gives at one point; the power is 67 -/
structure Output {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (c : Cst) (A R₀ : ℝ) (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h : ℕ → ℝ) (N : ℕ) : Prop where
  scal : ∃ C₅, Scalars (M := pmC d J P hor) (mGB d J) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (CN.thin c A) C₅ R₀ 67 h
    (init b ε P hor d J c.κ) N
  inv : ∀ j ≤ N, Inv (M := pmC d J P hor) (mGB d J) (Spn (famC (F0B b ε P hor d J c.κ 0))) agB c R₀ 67 h
    (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) j
  out : ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)},
    LabelOutput (c.Rj R₀ j) c.c₀ (h j) 67 (inside P hor d J r ρ 0) (torus b ε P hor d J c.κ r ρ τ c R₀ j 0).pot
      ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1)
  moments : PrefixMoments (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) N

set_option maxHeartbeats 3000000 in
/-- **The one-label estimates for the actual model.** -/
theorem stages {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, h 0 = B0 B ∧
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (U T E : Type) [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      LProbes b ε hor d J r ρ τ B → ∀ N, 0 < N → FH.C86P.Physical.Earlier b ε P hor d J c R₀ A N →
      Output b ε P hor d J c A R₀ r ρ τ h N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (FH.W13.Phys.cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,h0,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 U T E _ _ _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have S := HS (mGB d J) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (init b ε P hor d J c.κ) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu) (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have hk : 1/2 ≤ c.κ := (FH.B86S.slack_ok hc).1
  have st := start (P := P) (J := J) hD e0 hd h4 hk hp
  rw [← h0] at st
  have hC : 1 ≤ C := le_max_left _ _
  have hB := (le_max_right R₁ _).trans hR
  have wr := in_reg (P := P) hp.full
  have w0 := inside_proj P hor d J r ρ
  have iv := inv_all S hC hB le_rfl w0 wr hw st
  exact ⟨⟨_,S⟩,fun j hj => inv_thin A (iv j hj),
    fun j hj => out_thin A (fun a => (iv j hj.le).output S hC hB le_rfl w0 wr hw hj st.proj a),
    mom_thin A (moments_all S hC hB le_rfl w0 wr hw st)⟩

#print axioms weights
#print axioms start
#print axioms stages
end FH.W13.L.Phys
