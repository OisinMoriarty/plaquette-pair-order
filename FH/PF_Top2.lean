/-
FH.PF_Top2: **(C22)** in the abstract model: `|Zrep - Z^Φ_per| ≤ Z^Φ_per (e^b - 1)`, `b = ∑_A b_A` (`top_sum`); and `b ≤ |cells| e^{-λ_J W_J}` from `B_J ≤ 1` (`bk_sum`). No axioms, no `sorry`.
-/
import FH.PF_Top
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
theorem Te_nil {L : Fin 0 → Label M g} {E : M.Hist → ML M → ℂ} {y : Fld} : Te L E y = ∫ ω, E ω ∅ ∂M.mu g ∅ := by
  unfold Te
  have e : ∀ θ : ∀ i, (L i).Θ, inn L E y θ = ∫ ω, E ω ∅ ∂M.mu g ∅ := fun θ => by
    unfold inn
    have u : unM L θ = ∅ := rfl
    rw [u]; simp
  simp only [e]
  rw [show piM L = Measure.dirac (fun i => i.elim0) from Measure.pi_of_empty _, integral_dirac]
theorem expS {B : Type} (a : B → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b) (h : ∑' x, a x ≤ er b) : ∑' x : Ls B, (wf x.1 : ℝ≥0∞) * ∏ i, a (x.2 i) ≤ er (Real.exp b) := by
  rw [ls_exp, ← exp_sum b hb]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have e : er (b ^ n / n.factorial) = (wf n : ℝ≥0∞) * er b ^ n := by
    show ENNReal.ofReal _ = _ * ENNReal.ofReal b ^ n
    rw [← ENNReal.ofReal_pow hb, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold wf
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  rw [e]; exact mul_le_mul_left' (pow_le_pow_left' h n) _
/-- **(C22)** -/
theorem top_sum (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (ev : Ev M mG g) {Φ : Pot M} {F : Fam M g} {y : Fin 4 → ℝ} {r₀ r₁ Ct ct κ c₀ b : ℝ} {K : ℝ≥0} (hT : TopC M g Φ y r₀ r₁ Ct ct)
    (hE : EO mG g (fun ω G => M.w (fun i => (y i : ℂ)) ω * Complex.exp (Φ.tot (fun i => (y i : ℂ)) ω G)) K) (hS : LS mG agree (fun i => (y i : ℂ)) F.lab) (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ) (h2 : c₀ ≤ ct)
    (hL : ∀ a, TL mG agree κ (fun i => (y i : ℂ)) r₀ r₁ (F.lab a)) (hb : 0 ≤ b) (hs : ∑' a, er ((F.lab a).book c₀) ≤ er b) :
    Zn M g Φ (fun i => (y i : ℂ)) ≠ ⊤ ∧ ‖Zrep Φ F (fun i => (y i : ℂ)) - FH.C.Zper M g Φ (fun i => (y i : ℂ))‖ ≤ (Zn M g Φ (fun i => (y i : ℂ))).toReal * (Real.exp b - 1) := by
  let yc : Fld := fun i => (y i : ℂ)
  let E : M.Hist → ML M → ℂ := fun ω G => M.w yc ω * Complex.exp (Φ.tot yc ω G)
  have nE : ∀ ω G, ‖E ω G‖ₑ = er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω G).re) := fun ω G => by
    rw [← ofReal_norm, norm_mul, Complex.norm_exp]
  have mE : ∀ G, Measurable fun ω => er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω G).re) := fun G => by
    have : Measurable fun ω => ‖E ω G‖ₑ := (hE.meas.comp (measurable_id.prodMk measurable_const)).enorm
    simpa only [nE] using this
  set Z := Zn M g Φ yc with hZ
  have Zt : Z ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := K)) ((lintegral_congr fun ω => ?_).trans_le (hE.bd ∅)); exact (nE ω ∅).symm
  refine ⟨Zt, ?_⟩
  have s := Zs_sum (T := fun a => (F.lab a).S) ev hE hS
  let t : Ls F.ι → ℂ := fun x => ((wf x.1 : ℝ) : ℂ) * zt F.lab (fun a => (F.lab a).S) E yc x.2
  let x0 : Ls F.ι := ⟨0, fun i => i.elim0⟩
  have t0 : t x0 = FH.C.Zper M g Φ yc := by
    have hp : Pairwise fun i j : Fin 0 => Disjoint (F.lab (x0.2 i)).S (F.lab (x0.2 j)).S := fun i => i.elim0
    show ((wf 0 : ℝ) : ℂ) * (if Pairwise fun i j : Fin 0 => Disjoint (F.lab (x0.2 i)).S (F.lab (x0.2 j)).S then Te (fun i => F.lab (x0.2 i)) E yc else 0) = _
    rw [if_pos hp, Te_nil]; unfold wf FH.C.Zper; simp [E]
  have z : Zrep Φ F yc = ∑' x, t x := Zrep_eq ev hE hS
  have tb : ∀ x, ‖t x‖ₑ ≤ Z * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀)) := fun x => by
    rw [nw, mul_left_comm]
    refine mul_le_mul_left' ?_ _
    unfold zt; split_ifs with h
    · exact term_top hM hT mE ev.fin h0 h1 h2 (fun i => hL (x.2 i)) fun i k hik => h hik
    · simp
  have un : ∀ x : Ls F.ι, x.1 = 0 → x = x0 := by
    rintro ⟨n, p⟩ h; obtain rfl : n = 0 := h; congr 1; exact funext fun i => i.elim0
  have sp : ∑' x, t x = t x0 + ∑' x, (if x = x0 then 0 else t x) := s.tsum_eq_add_tsum_ite x0
  have total : ∑' x : Ls F.ι, Z * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀)) ≤ Z * er (Real.exp b) := by
    rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (expS (fun a => er ((F.lab a).book c₀)) hb hs) _
  have sp2 := ENNReal.tsum_eq_add_tsum_ite (f := fun x : Ls F.ι => Z * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀))) x0
  have v0 : Z * ((wf x0.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x0.2 i)).book c₀)) = Z := by
    show Z * ((wf 0 : ℝ≥0∞) * ∏ i : Fin 0, _) = Z
    unfold wf; simp
  have rest : Z + ‖∑' x, (if x = x0 then 0 else t x)‖ₑ ≤ Z * er (Real.exp b) := by
    refine le_trans ?_ total
    rw [sp2, v0]
    refine add_le_add_left ((enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun x => ?_)) _
    split_ifs
    · simp
    · exact tb x
  have e1 : Zrep Φ F yc - FH.C.Zper M g Φ yc = ∑' x, (if x = x0 then 0 else t x) := by rw [z, sp, t0, add_sub_cancel_left]
  show ‖Zrep Φ F yc - FH.C.Zper M g Φ yc‖ ≤ _
  rw [e1]
  have r2 := ENNReal.toReal_mono (ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top) rest
  rw [ENNReal.toReal_add Zt enorm_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, toReal_enorm] at r2
  linarith
/-- `∑_A b_A ≤ |cells| e^{-λ m₀}` if every integer is at least `m₀` -/
theorem bk_sum {F : Fam M g} {lam : ℝ} (hl : 0 ≤ lam) (hB : BLe c F lam 1) {m₀ : ℝ} (hm : ∀ a, m₀ ≤ (F.lab a).m) (hA : ∀ a, 0 ≤ (F.lab a).A) (hS : ∀ a, (F.lab a).S.Nonempty) :
    ∑' a, er ((F.lab a).book c.c₀) ≤ er (Fintype.card M.Cell * Real.exp (-(lam * m₀))) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have b0 : ∀ a, 0 ≤ (F.lab a).book c.c₀ := fun a => mul_nonneg (hA a) (Real.exp_pos _).le
  rw [show ∑ a ∈ T, er ((F.lab a).book c.c₀) = er (∑ a ∈ T, (F.lab a).book c.c₀) from (ENNReal.ofReal_sum_of_nonneg fun a _ => b0 a).symm]
  refine ENNReal.ofReal_le_ofReal ?_
  let v : F.ι → ℝ := fun a => (F.lab a).book c.c₀ * Real.exp (lam * (F.lab a).m)
  have v0 : ∀ a, 0 ≤ v a := fun a => mul_nonneg (b0 a) (Real.exp_pos _).le
  have key : ∑ a ∈ T, v a ≤ Fintype.card M.Cell := by
    calc _ ≤ ∑ a ∈ T, ∑ z : M.Cell, if z ∈ (F.lab a).S then v a else 0 := Finset.sum_le_sum fun a _ => by
          obtain ⟨z, hz⟩ := hS a
          refine le_trans ?_ (Finset.single_le_sum (f := fun z => if z ∈ (F.lab a).S then v a else 0) (fun z _ => by dsimp only; split_ifs <;> [exact v0 a; exact le_rfl]) (Finset.mem_univ z))
          dsimp only; rw [if_pos hz]
      _ = ∑ z : M.Cell, ∑ a ∈ T, if z ∈ (F.lab a).S then v a else 0 := Finset.sum_comm
      _ ≤ ∑ z : M.Cell, 1 := Finset.sum_le_sum fun z _ => by
          rw [← Finset.sum_filter]; exact hB z _ fun a ha => (Finset.mem_filter.1 ha).2
      _ = _ := by simp
  calc _ ≤ ∑ a ∈ T, v a * Real.exp (-(lam * m₀)) := Finset.sum_le_sum fun a _ => by
        show _ ≤ _ * Real.exp _ * Real.exp _
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (b0 a) (Real.one_le_exp (by have := mul_le_mul_of_nonneg_left (hm a) hl; linarith))
    _ = (∑ a ∈ T, v a) * Real.exp (-(lam * m₀)) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
end FH.PF
#print axioms FH.PF.bk_sum
#print axioms FH.PF.top_sum
