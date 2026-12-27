/-
V84S_Int. Integrability of the eleven joining terms of (H22) under the
effective law, and measurability of the primitive B at fixed times.
Inputs: `Interface.Probes` for the slopes, and `Tame`: at every history the
probed potential has bounded mass and measurable coefficients. `Tame` is
proved from group A of H.13 (modules W13_*, W13L_*)'s `Output` (W13.Phys.pot_meas, pot_sum); see `tame_of`.
-/
import FH.V84S_Field
import FH.W13_Need

open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical Function FH.HI FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need
open FH.W13.Phys (nE int_four cut_probes)

section jets
variable {α : Type} [Fintype α]
theorem probes_bound (p : Fin 4 → α → ℂ) (l : List (Fin 4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Jet α) u, ‖probes p X l u‖ ≤ C * X.mass := by
  induction l with
  | nil => exact ⟨1, zero_le_one, fun X u => by
      rw [one_mul]; exact Finset.single_le_sum (f := fun u => ‖X u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)⟩
  | cons i l ih =>
    obtain ⟨C, h0, h⟩ := ih
    refine ⟨∑ a, ‖p i a‖ * C, Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) h0, fun X u => ?_⟩
    change ‖if u i = none then _ else _‖ ≤ _
    split
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h X _) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) h0) (Jet.mass_nn X)

theorem probes_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Jet α} (hF : Jet.Coord F) (p : Fin 4 → α → ℂ) (l : List (Fin 4)) :
    Jet.Coord fun x => probes p (F x) l := by
  induction l with
  | nil => exact hF
  | cons i l ih =>
    intro u
    change Measurable fun x => if u i = none then ∑ a, p i a * probes p (F x) l (update u i (some a)) else 0
    split
    · exact Finset.measurable_sum _ fun a _ => (ih _).const_mul _
    · exact measurable_const
theorem blk_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Jet α} (hF : Jet.Coord F) (p : Fin 4 → α → ℂ) (S : Finset (Fin 4)) :
    Measurable fun x => blk p (F x) S := probes_meas hF p _ vacant
end jets

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {N : ℕ} {B : ℝ}

theorem dens_meas (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (t : T) (x : Pl d) :
    Measurable fun γ : HB d J => dens d J (Readout.sample u hu) γ t x := by
  have h : Measurable fun ω : Hs d => (((vl ω x (u t)).n : ℝ) : ℂ) := by
    refine FH.PD.hs_meas fun c => Complex.measurable_ofReal.comp ?_
    exact (measurable_of_countable (fun l : Letter => (l.n : ℝ))).comp
      (let_m fun l => vl_j c x measurable_id measurable_const l)
  exact h.comp measurable_subtype_coe

theorem dens_le (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (γ : HB d J) (t : T) (x : Pl d) :
    ‖dens d J (Readout.sample u hu) γ t x‖ ≤ 6 := by
  change ‖(((vl γ.1 x (u t)).n : ℝ) : ℂ)‖ ≤ 6
  rw [Complex.norm_real]
  exact (FH.W13.Phys.let_two _).trans (by norm_num)

/-- sums over the events of a history -/
theorem ev_meas (hm : ∀ a e, Measurable fun s => ρ s a e) (G : (E → ℂ) → ℂ) (hG : Measurable G) (h0 : G 0 = 0) :
    Measurable fun γ : HB d J => ∑ i, G (V84Z.slope d J ρ γ i) := by
  let S : Hs d → ℂ := fun ω => ∑ i, G (match ω.1.2.2 i with | .inl a => ρ (ω.2 i) (.inl a) | .inr _ => 0)
  have h : Measurable S := by
    refine FH.PD.hs_meas fun c => ?_
    change Measurable fun v : Fin c.1 → ℝ => ∑ i, G (match c.2.2 i with | .inl a => ρ (v i) (.inl a) | .inr _ => 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    cases c.2.2 i with
    | inl a => exact hG.comp (measurable_pi_lambda _ fun e => (hm _ e).comp (measurable_pi_apply i))
    | inr a =>
      change Measurable fun _ => G fun _ => 0
      exact measurable_const
  exact h.comp measurable_subtype_coe

theorem ev_le (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hB : 0 ≤ B) (γ : HB d J) (i : Fin γ.1.1.1) :
    ∑ e, ‖V84Z.slope d J ρ γ i e‖ ≤ B := by
  unfold V84Z.slope
  generalize γ.1.1.2.2 i = q
  cases q with
  | inl a => exact ho _ _
  | inr _ => simpa using hB

theorem sl_le (q : Coord T (Pl d) E → ℂ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ x, ‖q x‖ ≤ M) {g : E → ℂ} (hg : ∑ e, ‖g e‖ ≤ B) :
    ‖sl q g‖ ≤ M * B := by
  unfold sl
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
    ((Finset.mul_sum _ _ M).symm.le.trans (mul_le_mul_of_nonneg_left hg hM)))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq _) (norm_nonneg _)

variable (b ε P hor d J c R₀ N) in
/-- the potential of one family is measurable and of bounded mass -/
def Tame (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  (Jet.Coord fun γ : HB d J => (potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) ∧
    ∃ m : ℝ, ∀ γ : HB d J, ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅).mass ≤ m

theorem tame_of {A : ℝ} {r : Readout J T} {h : ℕ → ℝ} (o : FH.W13.Phys.Output b ε P hor d J c A R₀ r ρ τ h N) :
    Tame b ε P hor d J c R₀ N r ρ τ := ⟨FH.W13.Phys.pot_meas o, _, fun γ => FH.W13.Phys.pot_sum o _ γ ∅⟩

/-- polynomial growth of degree four in the number of events is integrable under the law -/
theorem law_int {r : Readout J T} (hT : Tame b ε P hor d J c R₀ N r ρ τ) (hτ : 0 ≤ P.τ)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N) {X : HB d J → ℂ} (hX : Measurable X) {K a : ℝ}
    (h : ∀ γ, ‖X γ‖ ≤ K * (a * (1 + nE γ.1))^4) : Integrable X (law b ε P hor d J c R₀ N) := by
  obtain ⟨-, m, hM⟩ := hT
  set Z := Zeff b ε P hor d J c R₀ N
  let w : HB d J → ℝ := fun γ => Real.exp ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re / Z
  have wm : Measurable w := (Real.measurable_exp.comp hm).div_const _
  have w0 : ∀ γ, 0 ≤ w γ := fun γ => by positivity
  have wl (γ) : w γ ≤ Real.exp m / Z := by
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
    have e : (scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ =
        Jet.zeroProbe ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
      have h1 := zero_WJ b ε P hor d J c R₀ r ρ τ N γ
      have h2 : Jet.zeroProbe (bareJ d J r ρ γ) = 0 := by
        unfold bareJ
        rw [map_add, map_sum, zero_linear, zero_add]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [logJ, map_sub, map_add, map_mul, map_pow, zero_linear]; norm_num
      rw [← h1]; unfold WJ; rw [map_add, h2, zero_add]
    rw [e]
    exact (Complex.re_le_norm _).trans ((zero_le_mass _).trans (hM γ))
  have hl : law b ε P hor d J c R₀ N = (muB P J 0 ∅).withDensity fun γ : HB d J => ((w γ).toNNReal : ENNReal) := rfl
  rw [hl, integrable_withDensity_iff_integrable_smul wm.real_toNNReal]
  refine (int_four (d := d) (J := J) hτ (Real.exp m / Z * K) a).mono'
    ((wm.real_toNNReal.smul hX).aestronglyMeasurable) (ae_of_all _ fun γ => ?_)
  change ‖((w γ).toNNReal : ℝ) • X γ‖ ≤ _
  rw [Real.coe_toNNReal _ (w0 γ), norm_smul, Real.norm_eq_abs, abs_of_nonneg (w0 γ), mul_assoc]
  exact mul_le_mul (wl γ) (h γ) (norm_nonneg _) (by positivity)

/-- growth at most C (1+n)^k -/
def Gr (k : ℕ) (X : HB d J → ℂ) : Prop := Measurable X ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ γ, ‖X γ‖ ≤ C * (1 + nE γ.1)^k

theorem Gr.up {k l : ℕ} (hkl : k ≤ l) {X : HB d J → ℂ} (h : Gr k X) : Gr l X := by
  obtain ⟨m, C, h0, h⟩ := h
  refine ⟨m, C, h0, fun γ => (h γ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ hkl) h0)⟩
  have : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  linarith
theorem Gr.add {k : ℕ} {X Y : HB d J → ℂ} (h : Gr k X) (h' : Gr k Y) : Gr k fun γ => X γ + Y γ := by
  obtain ⟨m, C, h0, h⟩ := h
  obtain ⟨m', C', h0', h'⟩ := h'
  refine ⟨m.add m', C + C', add_nonneg h0 h0', fun γ => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h γ) (h' γ)
theorem Gr.neg {k : ℕ} {X : HB d J → ℂ} (h : Gr k X) : Gr k fun γ => -X γ := by
  obtain ⟨m, C, h0, h⟩ := h
  exact ⟨m.neg, C, h0, fun γ => by rw [norm_neg]; exact h γ⟩
theorem Gr.mul {k l : ℕ} {X Y : HB d J → ℂ} (h : Gr k X) (h' : Gr l Y) : Gr (k+l) fun γ => X γ * Y γ := by
  obtain ⟨m, C, h0, h⟩ := h
  obtain ⟨m', C', h0', h'⟩ := h'
  refine ⟨m.mul m', C * C', mul_nonneg h0 h0', fun γ => ?_⟩
  rw [norm_mul, pow_add]
  calc _ ≤ (C * (1 + nE γ.1)^k) * (C' * (1 + nE γ.1)^l) :=
        mul_le_mul (h γ) (h' γ) (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem Gr.const (z : ℂ) : Gr 0 fun _ : HB d J => z :=
  ⟨measurable_const, ‖z‖, norm_nonneg _, fun γ => by simp⟩

theorem Gr.int {r : Readout J T} (hT : Tame b ε P hor d J c R₀ N r ρ τ) (hτ : 0 ≤ P.τ)
    (hm : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N) {k : ℕ} (hk : k ≤ 4) {X : HB d J → ℂ} (h : Gr k X) :
    Integrable X (law b ε P hor d J c R₀ N) := by
  obtain ⟨m, C, h0, h⟩ := h.up hk
  exact law_int hT hτ hm hZ m (K := C) (a := 1) fun γ => by rw [one_mul]; exact h γ

theorem Tame.gr {r : Readout J T} (hT : Tame b ε P hor d J c R₀ N r ρ τ) (p : Fin 4 → Coord T (Pl d) E → ℂ) (S : Finset (Fin 4)) :
    Gr 0 fun γ : HB d J => blk p ((potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) S := by
  obtain ⟨hF, m, hm⟩ := hT
  obtain ⟨C, h0, h⟩ := probes_bound p ((List.finRange 4).filter (· ∈ S))
  refine ⟨blk_meas hF p S, C * |m|, by positivity, fun γ => ?_⟩
  rw [pow_zero, mul_one]
  exact (h _ _).trans (mul_le_mul_of_nonneg_left ((hm γ).trans (le_abs_self m)) h0)

theorem rd_gr (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (q : Coord T (Pl d) E → ℂ) :
    Gr 0 fun γ : HB d J => rd q (dens d J (Readout.sample u hu) γ) := by
  refine ⟨Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun x _ => (dens_meas u hu t x).const_mul _,
    ∑ t, ∑ x, ‖q (.inl (t,x))‖ * 6, by positivity, fun γ => ?_⟩
  rw [pow_zero, mul_one]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (dens_le u hu γ t x) (norm_nonneg _)

theorem sup_le (q : Coord T (Pl d) E → ℂ) (x) : ‖q x‖ ≤ ∑ y, ‖q y‖ :=
  Finset.single_le_sum (f := fun y => ‖q y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

theorem sl_gr (hm : ∀ a e, Measurable fun s => ρ s a e) (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hB : 0 ≤ B)
    (q : Coord T (Pl d) E → ℂ) : Gr 1 fun γ : HB d J => ∑ i, sl q (V84Z.slope d J ρ γ i) := by
  have hS : 0 ≤ (∑ y, ‖q y‖) * B := by positivity
  refine ⟨ev_meas hm (sl q) (Finset.measurable_sum _ fun e _ => (measurable_pi_apply e).const_mul _) (by simp [sl]),
    _, hS, fun γ => ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => sl_le q (by positivity) (sup_le q) (ev_le ho hB γ i)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (by change (nE γ.1 : ℝ) ≤ _; linarith) hS

theorem sl2_gr (hm : ∀ a e, Measurable fun s => ρ s a e) (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hB : 0 ≤ B)
    (q q' : Coord T (Pl d) E → ℂ) :
    Gr 1 fun γ : HB d J => ∑ i, sl q (V84Z.slope d J ρ γ i) * sl q' (V84Z.slope d J ρ γ i) := by
  have hS : 0 ≤ ((∑ y, ‖q y‖) * B) * ((∑ y, ‖q' y‖) * B) := by positivity
  have mm (q : Coord T (Pl d) E → ℂ) : Measurable (sl q) :=
    Finset.measurable_sum _ fun e _ => (measurable_pi_apply e).const_mul _
  refine ⟨ev_meas hm (fun g => sl q g * sl q' g) ((mm q).mul (mm q')) (by simp [sl]), _, hS, fun γ => ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (((∑ y, ‖q y‖) * B) * ((∑ y, ‖q' y‖) * B)) fun i _ => ?_).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (sl_le q (by positivity) (sup_le q) (ev_le ho hB γ i)) (sl_le q' (by positivity) (sup_le q') (ev_le ho hB γ i)) (norm_nonneg _) (by positivity)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by change (nE γ.1 : ℝ) ≤ _; linarith) hS

/-- **Every joining term is integrable.** -/
theorem item_int {u : T → ℝ} {hu : ∀ t, 0 ≤ u t ∧ u t ≤ J} (hT : Tame b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ)
    (hτ : 0 ≤ P.τ) (hs : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N)
    (hm : ∀ a e, Measurable fun s => ρ s a e) (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hB : 0 ≤ B)
    (p : Fin 4 → Coord T (Pl d) E → ℂ) (o1 o3 : ℂ) (n : Fin 11) :
    Integrable (fun γ => item p o1 o3 (dens d J (Readout.sample u hu) γ) (V84Z.slope d J ρ γ)
      ((potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅) n) (law b ε P hor d J c R₀ N) := by
  have w := hT.gr p
  have A := (sl_gr (J := J) (d := d) hm ho hB (p 0)).add ((w {0}).up zero_le_one)
  have A' := (sl_gr (J := J) (d := d) hm ho hB (p 2)).add ((w {2}).up zero_le_one)
  have R := ((rd_gr u hu (p 1)).add (w {1})).add (Gr.const o1)
  have R' := ((rd_gr u hu (p 3)).add (w {3})).add (Gr.const o3)
  have AA := (sl2_gr (J := J) (d := d) hm ho hB (p 0) (p 2)).neg.add ((w {0,2}).up zero_le_one)
  have go {k : ℕ} (hk : k ≤ 4) {X : HB d J → ℂ} (h : Gr k X) := h.int hT hτ hs hZ hk
  fin_cases n
  · exact go (by norm_num) ((AA.mul R).mul R')
  · exact go (by norm_num) (((w {1,3}).mul A).mul A')
  · exact go (by norm_num) (((w {0,3}).mul R).mul A')
  · exact go (by norm_num) (((w {1,2}).mul A).mul R')
  · exact go (by norm_num) (AA.mul (w {1,3}))
  · exact go (by norm_num) ((w {0,3}).mul (w {1,2}))
  · exact go (by norm_num) ((w {0,1,2}).mul R')
  · exact go (by norm_num) ((w {0,2,3}).mul R)
  · exact go (by norm_num) ((w {0,1,3}).mul A')
  · exact go (by norm_num) ((w {1,2,3}).mul A)
  · exact go (by norm_num) (w {0,1,2,3})

/-- `Match.int4` -/
theorem I4_int (hp : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hm : ∀ a e, Measurable fun s => ρ s a e) (hB : 0 ≤ B)
    (hT : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Tame b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hτ : 0 ≤ P.τ) (hs : Measurable fun γ : HB d J => ((scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
    (hZ : 0 < Zeff b ε P hor d J c R₀ N) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m s s' e e' k k' n) :
    Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k k' n) (law b ε P hor d J c R₀ N) := by
  refine item_int (hT m _ (u4_mem J m s s' k k')) hτ hs hZ (fun x i => ?_) (fun t x => ?_) hB _ _ _ n
  · exact Measurable.ite (bin_meas _ _ i.1) (hm x i.2) measurable_const
  · exact FH.W13.Phys.disj_sum (bins (J := J) (m^2)).disj t (ρ t x) hB (hp t x)

/-- hypothesis hB of `field_of`: B at a fixed time is measurable -/
theorem B_meas (hD : D.Good) (h₂ : 2 ≤ d) (hT : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      Tame b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ) (k : Fin J) (s : ℝ) (x : HI.Site d) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Measurable fun γ : HB d J => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s := by
  let f : HI.Site d → ℝ := Pi.single x 1
  let p : Fin 4 → Coord Bool (Pl d) E → ℂ := fun _ => V84Z.row f false
  have hu := uv_mem (J := J) k.isLt ⟨h0, h1⟩
  have h : Measurable fun γ : HB d J => ((∑ y, f y * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 y s : ℝ) : ℂ) := by
    have e (γ : HB d J) := B_read (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) hD h₂
      k.isLt ⟨h0, h1⟩ hu false rfl f 1 p rfl γ
    simp only [← e]
    exact (rd_gr (uv k s) hu (p 1)).1.add ((hT _ hu).gr p {1}).1
  have h2 := Complex.measurable_re.comp h
  have e2 : (Complex.re ∘ fun γ : HB d J => ((∑ y, f y * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 y s : ℝ) : ℂ)) =
      fun γ => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s := by
    funext γ
    simp [f, Pi.single_apply]
  rwa [e2] at h2
end FH.V84S
#print axioms FH.V84S.item_int
#print axioms FH.V84S.I4_int
#print axioms FH.V84S.B_meas
