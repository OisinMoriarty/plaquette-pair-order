/-
I1_Curr. The currents of (H22) as weights over the bins of one unit cell:
partial sums over the bins whose density time lies in an interval are at most
the growth bound `Ab`, and on the edge bins at most `K8.Se`, which tends to 0.
-/
import FH.I1_Grid
import FH.I1_Fun
import FH.K8_Edge
import FH.J86M_Finite

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I1
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT FH.J86M FH.K8
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.W13.Phys (nE)

/-- the increments over the bins of the part z of the cell κ -/
def gz (J m : ℕ) (s : Bool) (κ : ℕ) (z : Fin 3) (G : ℝ → ℝ → ℝ) (l : Fin (m^2)) : ℝ :=
  if l ∈ part J m s κ z then G (loc J m κ l) (loc J m κ (l+1)) else 0

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ}

/-- growth bound of all currents -/
def Ab (Cs ν δ₀ R₀ : ℝ) (γ : HB d J) : ℝ := 2 * nE γ.1 + 2 * |HR.varpi Cs (1/2) ν δ₀ R₀ (1/2)|
theorem Ab_nn (Cs ν δ₀ R₀ : ℝ) (γ : HB d J) : 0 ≤ Ab Cs ν δ₀ R₀ γ := by unfold Ab; positivity

def W1 (w : Link d → ℝ) : ℝ := ∑ i, |w i|
theorem W1_nn (w : Link d → ℝ) : 0 ≤ W1 w := Finset.sum_nonneg fun _ _ => abs_nonneg _

section curr
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N)
  (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

theorem X_le (w : Link d → ℝ) (k : ℕ) (s t : ℝ) (γ : HB d J) {B : ℝ} (h : ∀ e, |(𝐐).inc (𝐐).A e k s t γ| ≤ B) :
    |(𝐐).X (𝐐).A w k s t γ| ≤ W1 w * B := by
  unfold HR.Path.X W1
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

theorem X_inc (w : Link d → ℝ) (k : ℕ) (γ : HB d J) : Increments fun s t => (𝐐).X (𝐐).A w k s t γ := by
  intro s t u
  unfold HR.Path.X HR.Path.inc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

include hD h hm hloc h9 hν hδ hC
theorem inc_le {γ : HB d J} (hγ : γ ∈ Ts d J) (e : Link d) {κ : ℕ} (hκ : κ < J) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ 1) :
    |(𝐐).inc (𝐐).A e κ s t γ| ≤ Ab Cs c.ν δ₀ R₀ γ := by
  change |wch P J c R₀ N q h₂ 0 e κ t γ - wch P J c R₀ N q h₂ 0 e κ s γ| ≤ _
  rw [wch_inc q h₂ hD h hm hloc h9 hν hδ hC κ 0 e s t h0 h1 γ hγ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (evs_abs (fun x => chO_le q 0 x e) κ s t γ.1).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    unfold evs
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun j _ => ?_).trans (by simp [nE])
    split_ifs
    · unfold onLink; split
      · split_ifs <;> norm_num
      · norm_num
    · norm_num
  · refine (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hκ e 0 s t h0 h1 h2 γ hγ).trans ?_
    have a1 := Dl_nn q h₂ hD h hm hloc h9 hν hδ hC hκ e 0 s le_rfl h0 (h1.trans h2) γ hγ
    have a2 := Dl_nn q h₂ hD h hm hloc h9 hν hδ hC hκ e t 1 (h0.trans h1) h2 le_rfl γ hγ
    have b1 := modulus q h₂ hD h hm hloc h9 hκ e 0 (1/2) le_rfl (by norm_num) (by norm_num) (by norm_num) γ hγ
    have b2 := modulus q h₂ hD h hm hloc h9 hκ e (1/2) 1 (by norm_num) (by norm_num) le_rfl (by norm_num) γ hγ
    have e1 : (1/2 : ℝ) - 0 = 1/2 := by norm_num
    have e2 : (1 : ℝ) - 1/2 = 1/2 := by norm_num
    rw [e1] at b1; rw [e2] at b2
    have v := le_abs_self (HR.varpi Cs (1/2) c.ν δ₀ R₀ (1/2))
    unfold HR.Path.inc at *
    linarith

/-- all parts -/
theorem part_all {γ : HB d J} (hγ : γ ∈ Ts d J) (w : Link d → ℝ) {κ : ℕ} (hκ : κ < J) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s : Bool) (z : Fin 3) :
    Part (gz J m s κ z fun s t => (𝐐).X (𝐐).A w κ s t γ) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) (W1 w * Ab Cs c.ν δ₀ R₀ γ) := fun I hI =>
  grid_sum (Nat.pos_of_ne_zero (NeZero.ne J)) hm0 hd s hκ z (X_inc q h₂ w κ γ)
    (fun _ _ h0 h1 h2 => X_le q h₂ w κ _ _ γ fun e => inc_le q h₂ hD h hm hloc h9 hν hδ hC hγ e hκ h0 h1 h2) I hI

/-- the edge parts -/
theorem part_edge : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ γ ∈ Ts d J, ∀ (w : Link d → ℝ) (κ : ℕ), κ < J → ∀ (s : Bool) (z : Fin 3), z ≠ 0 →
    Part (gz J m s κ z fun s t => (𝐐).X (𝐐).A w κ s t γ) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) (W1 w * Se Cs c.ν δ₀ R₀ (J/m) γ) := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
  filter_upwards [edge_run q h₂ hD h hm hloc h9 hν hδ hC, eventually_gt_atTop 0] with m H hm0 hd γ hγ w κ hκ s z hz I hI
  have ed (l : Fin (m^2)) (hl : l ∈ part J m s κ z) : Edge J m 1 s l := by
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨a, b⟩ := hl
    unfold side at b
    unfold Edge
    rw [a]
    split_ifs at b with x y
    · exact .inl x
    · exact absurd b.symm hz
    · exact .inr (not_lt.1 y)
  have uc (l : Fin (m^2)) (hl : l ∈ part J m s κ z) : FH.K9.ucell J m l = κ := (Finset.mem_filter.1 hl).2.1
  refine part_run (X_inc q h₂ w κ γ) (mul_nonneg (W1_nn w) (Se_nn ..)) (loc J m κ) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) _ (fun i hi j hj hij => ?_)
    (part_conv s κ z) (part_order hJ hm0 hd s hκ z) I hI
  refine X_le q h₂ w κ _ _ γ fun e => ?_
  have := H hd γ hγ 0 e 1 le_rfl s i j hij j.isLt ((uc i hi).trans (uc j hj).symm) (ed i hi) (ed j hj)
  rw [uc i hi] at this
  exact this
end curr

/-! ### the limit -/
theorem Se_zero {Cs ν δ₀ R : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
    Tendsto (fun m : ℕ => Se Cs ν δ₀ R (J/m) γ) atTop (𝓝 0) := by
  have v := vs_lim (R₀ := R) hν hδ hC
  filter_upwards [FH.C86.law_ac.ae_le (K9.tick_ae P d J)] with γ hγ
  have k : Tendsto (fun δ => Se Cs ν δ₀ R δ γ) (𝓝[>] 0) (𝓝 0) := by
    refine v.congr' ?_
    filter_upwards [(cnt_zero hγ).filter_mono nhdsWithin_le_nhds] with δ h
    unfold Se; rw [h, mul_zero, zero_add]
  exact k.comp (to_zero J)

theorem Se_dom {Cs ν δ₀ R : ℝ} (hν : 0 < ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) : ∀ᶠ m : ℕ in atTop, ∀ γ : HB d J,
    Se Cs ν δ₀ R (J/m) γ ≤ 2 * nE γ.1 + 1 := by
  have v := (vs_lim (R₀ := R) hν hδ hC).comp (to_zero J)
  filter_upwards [v.eventually (ge_mem_nhds one_pos)] with m h γ
  have := cnt_le (J/m : ℝ) γ.1
  unfold Se
  have h' : vs Cs ν δ₀ R (J/m) ≤ 1 := h
  linarith

/-- dominated convergence along the multiples of J -/
theorem dct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (J : ℕ) {X : ℕ → Ω → ℂ} {B : Ω → ℝ} (hB : Integrable B μ)
    (hX : ∀ᶠ m : ℕ in atTop, J ∣ m → AEStronglyMeasurable (X m) μ) (hb : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ᵐ ω ∂μ, ‖X m ω‖ ≤ B ω)
    (hl : ∀ᵐ ω ∂μ, ∀ r : ℝ, 0 < r → ∀ᶠ m : ℕ in atTop, J ∣ m → ‖X m ω‖ < r) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ ω, X m ω ∂μ‖ < g := by
  have key : Tendsto (fun m => ∫ ω, X m ω ∂μ) (atTop ⊓ 𝓟 {m | J ∣ m}) (𝓝 (∫ _, (0:ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence B (eventually_inf_principal.2 hX)
      (eventually_inf_principal.2 hb) hB ?_
    filter_upwards [hl] with ω h
    rw [Metric.tendsto_nhds]
    intro r hr
    rw [eventually_inf_principal]
    exact (h r hr).mono fun m h' hd => by simpa using h' hd
  have := (Metric.tendsto_nhds.1 key) g hg
  rw [eventually_inf_principal] at this
  exact this.mono fun m h hd => by simpa using h hd
end FH.I1
#print axioms FH.I1.part_all
#print axioms FH.I1.part_edge
#print axioms FH.I1.Se_zero
