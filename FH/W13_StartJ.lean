/-
FH.W13_StartJ. `Start` for the probed primary family of the torus. The starting allowance depends on the probe norm only.
-/
import FH.W13_Start
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical
open FH.B86A (liftA)

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
local notation "𝐘" => Ysy b ε hor d

theorem failed_grid {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hc : cfg b ε hor d J Z θ) :
    ∑ x : Pl d, ∑ k ∈ Finset.range J, |C86B.failedQ b ε hor θ x (k:ℝ)| ≤ 6 * (Z.card : ℝ) := by
  have h : ∀ x : Pl d, ∀ k ∈ Finset.range J, |C86B.failedQ b ε hor θ x (k:ℝ)| ≤
      6 * (if ((x : Sl d),FH.PA.tj J (k:ℤ)) ∈ Z then (1:ℝ) else 0) := by
    intro x k hk
    by_cases hz : ((x : Sl d),FH.PA.tj J (k:ℤ)) ∈ Z
    · rw [if_pos hz, mul_one]; exact C86B.failed_bound b ε hor θ x k
    · rw [if_neg hz]
      have : stt θ (k:ℝ) (x : Sl d) = none := by
        by_contra hn
        have := hc.2.2 (foot_of b ε hor (J := J) (θ := θ) (x := x) (Nat.cast_nonneg k) (by exact_mod_cast Finset.mem_range.1 hk) hn)
        rw [Int.floor_natCast] at this
        exact hz this
      unfold C86B.failedQ
      rw [this]; simp [C86B.residual]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum (h x)).trans ?_
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_product']
  have e : ∑ p ∈ (Finset.univ : Finset (Pl d)) ×ˢ Finset.range J, (if ((p.1 : Sl d),FH.PA.tj J (p.2:ℤ)) ∈ Z then (1:ℝ) else 0) =
      (((Finset.univ : Finset (Pl d)) ×ˢ Finset.range J).filter fun p => ((p.1 : Sl d),FH.PA.tj J (p.2:ℤ)) ∈ Z).card := by
    rw [Finset.card_filter]; push_cast; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl
  rw [e]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun p : Pl d × ℕ => ((p.1 : Sl d),FH.PA.tj J (p.2:ℤ))) (fun p hp => (Finset.mem_filter.1 hp).2) ?_)
  intro p hp q hq he
  have hp := Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
  have hq := Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2
  have h1 : p.1 = q.1 := (Prod.mk.inj he).1
  have h2 : FH.PA.tj J (p.2:ℤ) = FH.PA.tj J (q.2:ℤ) := (Prod.mk.inj he).2
  have h2 := congrArg Fin.val h2
  simp only [FH.PA.tj] at h2
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hp), Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hq)] at h2
  exact Prod.ext h1 (by simpa using h2)

theorem step_bound (hD : D.Good) (v : (𝐘).V) (hoff : ∀ x, x ∉ v.1.X D → v.2.1 x = b.lab .e ∧ v.2.2 x = b.lab .e) :
    ∑ x : Pl d, |C86B.stepQ b ε hor v x - C86B.stepP b ε hor v x| ≤ 12 * ((v.1.X D).card : ℝ) := by
  have h : ∀ x : Pl d, |C86B.stepQ b ε hor v x - C86B.stepP b ε hor v x| ≤ if (x : Sl d) ∈ v.1.X D then (12:ℝ) else 0 := by
    intro x
    split_ifs with hx
    · have r : ∀ i : b.Λ, |C86B.residual b (mask (Y := 𝐘) i)| ≤ 6 := by
        intro i
        cases mask (Y := 𝐘) i with
        | none => simp [C86B.residual]
        | some i => exact q_le b i
      have e : C86B.stepQ b ε hor v x - C86B.stepP b ε hor v x =
          C86B.residual b (mask (Y := 𝐘) (v.2.2 x)) - C86B.residual b (mask (Y := 𝐘) (v.2.1 x)) := by
        rw [C86B.stepQ, C86B.stepP, C86B.split_q b ε hor (d := d) hD (v.2.2 x), C86B.split_q b ε hor (d := d) hD (v.2.1 x)]
        ring
      rw [e]
      exact (abs_sub _ _).trans (by linarith [r (v.2.2 x), r (v.2.1 x)])
    · obtain ⟨h1,h2⟩ := hoff x hx
      rw [C86B.stepQ, C86B.stepP, h1, h2]; simp
  refine (Finset.sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  exact congrArg Finset.card (Finset.filter_univ_mem _)

/-- the readout norm of the failed density -/
theorem extra_total (hD : D.Good) {r : Readout J T} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ B * |a|)
    {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hc : cfg b ε hor d J Z θ)
    (hn : ∀ k, sit b (FHG.tor d) ((θ.1.2.1 k).1.mat D ε hor) (θ.1.2.1 k).2.2 (θ.1.2.1 k).2.1 ≠ 0) :
    ∑ x : Pl d, rnorm r (C86B.failedQ b ε hor θ x) ≤ B * (6 * Z.card + 24 * dtot θ) := by
  have one : ∀ x : Pl d, rnorm r (C86B.failedQ b ε hor θ x) ≤ B * (∑ k ∈ Finset.range J, |C86B.failedQ b ε hor θ x (k:ℝ)| +
      ∑ k, |C86B.stepQ b ε hor (θ.1.2.1 k) x - C86B.stepP b ε hor (θ.1.2.1 k) x|) := by
    intro x
    refine rnorm_step r (NeZero.pos J) hB hr _ (C86B.residual b (θ.1.2.2 x)) _ (fun k => Set.Ici (θ.2 k)) (fun k => isUpperSet_Ici _) fun u _ _ => ?_
    have := C86B.failed_prefix b ε hor hD hc.1 hc.2.1.2 x u
    simp only [Set.indicator_apply, Set.mem_Ici]
    linarith
  refine (Finset.sum_le_sum fun x _ => one x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (failed_grid hc) ?_) hB
  rw [Finset.sum_comm]
  unfold dtot
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (step_bound hD _ fun x hx => hc.1.off k x hx).trans ?_
  have h1 := (flow_le hD b ε hor (θ.1.2.1 k).1 (hc.1.off k) (hn k)).2
  have h2 : 1 ≤ (θ.1.2.1 k).1.deg := (FH.PC.X_facts (D := D) (θ.1.2.1 k).1).2.2
  have h3 : (((θ.1.2.1 k).1.X D).card : ℝ) ≤ 2 * (θ.1.2.1 k).1.deg := by exact_mod_cast (show _ ≤ 2 * (θ.1.2.1 k).1.deg by omega)
  change _ ≤ 24 * ((θ.1.2.1 k).1.deg : ℝ)
  linarith

/-- constant of the primary jets -/
def cJ (B : ℝ) : ℝ := 3 * Real.exp 1 * (96 * B)^4

set_option maxHeartbeats 3000000 in
theorem primary_mass (hD : D.Good) {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B κ : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (a : (init b ε P hor d J κ).ι) (γ G θ s) :
    (((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s).mass ≤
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
  · rw [h0, path_zero, Jet.mass_zero]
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
  refine (path_mass big F _ _ _ (fun i => ?_) ?_ ?_).trans ?_
  · unfold FH.C86Z.Physical.factor; split_ifs <;> simp
  · have := extra_total hD (by linarith) hp.read hc hn
    rw [Finset.sum_comm]
    change 4 * ∑ x : Pl d, rnorm r (C86B.failedQ b ε hor θ.1 x) ≤ _
    nlinarith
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

/-- the starting allowance -/
def B0 (B : ℝ) : ℝ := max 0 (Real.log (8^4 * cJ B))

set_option maxHeartbeats 3000000 in
theorem primary_bound (hD : D.Good) {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (𝐘).V → E → ℂ} {B κ : ℝ}
    (hp : Interface.Probes b ε hor d J r ρ τ B) (hκ : 1/2 ≤ κ) (a : (init b ε P hor d J κ).ι) :
    Bound κ (liftA (B0 B) ((init b ε P hor d J κ).lab a)).A ((primaryJ b ε P hor d J κ r τ 0).lab a) := by
  have hB := hp.one
  have hJ : 0 < cJ B := by unfold cJ; positivity
  have A0 : 0 ≤ ((init b ε P hor d J κ).lab a).A := ENNReal.toReal_nonneg
  refine ⟨mul_nonneg A0 (Real.exp_pos _).le, ae_of_all _ fun θ s _ γ G => ?_⟩
  haveI : IsEmpty ((init b ε P hor d J κ).lab a).nF := inferInstanceAs (IsEmpty Empty)
  have hi : ((init b ε P hor d J κ).lab a).ind γ G s = 1 := Finset.prod_of_isEmpty _
  rw [hi, mul_one]
  by_cases h0 : ((primaryJ b ε P hor d J κ r τ 0).lab a).val γ G θ s = 0
  · rw [h0, Jet.mass_zero]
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

#print axioms extra_total
#print axioms primary_mass
#print axioms primary_bound
end FH.W13.Phys
