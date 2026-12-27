/-
K9_Size. Bounds of the pieces of (H19) at one retained history. The bound F of
the local (H8) serves for all bins at once (`co_sum`).
-/
import FH.K9_Split

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz KK two DenLoc cl cl_units)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E} {m : ℕ}
  {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
  {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) {γ : HB d J} (hγ : γ ∈ Tz d J)
include hF h8 hp hγ

theorem co_sum (s s' : Bool) (a : Lab' b ε P hor d J c R₀ N) (e : Link d)
    (v : Fin (m^2) → Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E))) (hv : ∀ k, v k 0 = some (.inr (k,l e))) :
    ∑ k, ‖co b ε P hor J c R₀ N ρ τ m s s' k a γ (v k)‖ ≤ F a.1 :=
  ext hF h8 hp (by simp; norm_num) m (fun k => u3 J m s s' k) (fun k => u3_mem J m s s' k) a.1 hγ v 0 fun k => ⟨_, hv k⟩

/-- a weighted sum over the bins in question -/
theorem co_w (s s' : Bool) (a : Lab' b ε P hor d J c R₀ N) (e : Link d)
    (v : Fin (m^2) → Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E))) (hv : ∀ k, v k 0 = some (.inr (k,l e)))
    (p : Fin (m^2) → Prop) [DecidablePred p] (w : Fin (m^2) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ k, p k → ‖w k‖ ≤ C) :
    ‖∑ k, if p k then co b ε P hor J c R₀ N ρ τ m s s' k a γ (v k) * w k else 0‖ ≤ F a.1 * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (co_sum (l := l) hF h8 hp hγ s s' a e v hv) hC)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs with h
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw k h) (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem Kl_le (a : Lab' b ε P hor d J c R₀ N) (z : Link d × Fin J) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ r s (k : Fin (m^2)), kc J k = z.2 → ‖Wc b ε P hor J c R₀ N f o m r s k z.1 γ‖ ≤ C) :
    ‖Kl b ε P hor J c R₀ N ρ τ f o l m a γ z‖ ≤ F a.1 * (C * C) :=
  avB_norm fun s s' => co_w (l := l) hF h8 hp hγ s s' a z.1 (fun k => s0 l m k z.1) (fun k => by simp [s0]) (fun k => kc J k = z.2)
    (fun k => Wc b ε P hor J c R₀ N f o m false s k z.1 γ * Wc b ε P hor J c R₀ N f o m true s' k z.1 γ) (mul_nonneg hC hC) fun k hk => by
    beta_reduce
    rw [norm_mul]; exact mul_le_mul (hw _ _ k hk) (hw _ _ k hk) (norm_nonneg _) hC

theorem Klv_le (a : Lab' b ε P hor d J c R₀ N) (z : Link d × Fin J) (x : J86.Cell d J) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ r s (k : Fin (m^2)), kc J k = z.2 → ‖Wc b ε P hor J c R₀ N f o m r s k z.1 γ‖ ≤ C) :
    ‖Klv b ε P hor J c R₀ N ρ τ f o l m a γ z x‖ ≤ F a.1 * C := by
  unfold Klv
  have h1 : ‖avB (fun s s' => ∑ k : Fin (m^2), if kc J k = z.2 ∧ dc J (u3 J m s s' k false) = x.2 then
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k z.1 x.1) * Wc b ε P hor J c R₀ N f o m true s' k z.1 γ else 0)‖ ≤ F a.1 * C :=
    avB_norm fun s s' => co_w (l := l) hF h8 hp hγ s s' a z.1 (fun k => s1 l m k z.1 x.1) (fun k => by simp [s1, s0])
      (fun k => kc J k = z.2 ∧ dc J (u3 J m s s' k false) = x.2) (fun k => Wc b ε P hor J c R₀ N f o m true s' k z.1 γ) hC fun k hk => hw _ _ k hk.1
  have h2 : ‖avB (fun s s' => ∑ k : Fin (m^2), if kc J k = z.2 ∧ dc J (u3 J m s s' k true) = x.2 then
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k z.1 x.1) * Wc b ε P hor J c R₀ N f o m false s k z.1 γ else 0)‖ ≤ F a.1 * C :=
    avB_norm fun s s' => co_w (l := l) hF h8 hp hγ s s' a z.1 (fun k => s3 l m k z.1 x.1) (fun k => by simp [s3, s0])
      (fun k => kc J k = z.2 ∧ dc J (u3 J m s s' k true) = x.2) (fun k => Wc b ε P hor J c R₀ N f o m false s k z.1 γ) hC fun k hk => hw _ _ k hk.1
  rw [norm_mul, show ‖(2:ℂ)⁻¹‖ = 2⁻¹ by simp]
  have := (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

theorem Kvv_le (a : Lab' b ε P hor d J c R₀ N) (z : Link d × Fin J) (x y : J86.Cell d J) :
    ‖Kvv b ε P hor J c R₀ N ρ τ l m a γ z x y‖ ≤ F a.1 :=
  avB_norm fun s s' => by
    have := co_w (l := l) hF h8 hp hγ s s' a z.1 (fun k => s4 l m k z.1 x.1 y.1) (fun k => by simp [s4, s1, s0])
      (fun k => kc J k = z.2 ∧ dc J (u3 J m s s' k false) = x.2 ∧ dc J (u3 J m s s' k true) = y.2) (fun _ => 1) zero_le_one (fun _ _ => by simp)
    simpa using this

theorem Er1_le (a : Lab' b ε P hor d J c R₀ N) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h1 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ‖ ≤ C) (h2 : ∀ r s (k : Fin (m^2)) e, ‖Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ C)
    (h3 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ - Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ δ) :
    ‖Er1 b ε P hor J c R₀ N ρ τ f o l m a γ‖ ≤ Fintype.card (Link d) * (F a.1 * (2 * C * δ)) :=
  avB_norm fun s s' => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (F a.1 * (2 * C * δ)) fun e _ => ?_).trans (by rw [nsmul_eq_mul, Finset.card_univ]))
    have := co_w (l := l) hF h8 hp hγ s s' a e (fun k => s0 l m k e) (fun k => by simp [s0]) (fun _ => True)
      (fun k => Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ -
        Wc b ε P hor J c R₀ N f o m false s k e γ * Wc b ε P hor J c R₀ N f o m true s' k e γ) (C := 2 * C * δ) (by positivity) fun k _ => by
        beta_reduce
        rw [show ∀ x y x' y' : ℂ, x * y - x' * y' = (x - x') * y + x' * (y - y') from fun x y x' y' => by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have := mul_le_mul (h3 false s k e) (h1 true s' k e) (norm_nonneg _) hδ
        have := mul_le_mul (h2 false s k e) (h3 true s' k e) (norm_nonneg _) hC
        linarith
    simpa using this

theorem Er2_le (a : Lab' b ε P hor d J c R₀ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (h3 : ∀ r s (k : Fin (m^2)) e, ‖Ww b ε P hor J c R₀ N f o m r s k e γ - Wc b ε P hor J c R₀ N f o m r s k e γ‖ ≤ δ) :
    ‖Er2 b ε P hor J c R₀ N ρ τ f o l m a γ‖ ≤ (∑ e, ∑ x, |f e x|) * (F a.1 * (2 * δ)) :=
  avB_norm fun s s' => by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [Finset.sum_comm, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Finset.sum_add_distrib]
    have g1 := co_w (l := l) hF h8 hp hγ s s' a e (fun k => s1 l m k e x) (fun k => by simp [s1, s0]) (fun _ => True)
      (fun k => Ww b ε P hor J c R₀ N f o m true s' k e γ - Wc b ε P hor J c R₀ N f o m true s' k e γ) hδ fun k _ => h3 _ _ k e
    have g2 := co_w (l := l) hF h8 hp hγ s s' a e (fun k => s3 l m k e x) (fun k => by simp [s3, s0]) (fun _ => True)
      (fun k => Ww b ε P hor J c R₀ N f o m false s k e γ - Wc b ε P hor J c R₀ N f o m false s k e γ) hδ fun k _ => h3 _ _ k e
    simp only [if_true] at g1 g2
    refine (norm_add_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq (by ring)))
end FH.K9
#print axioms FH.K9.Kl_le
#print axioms FH.K9.Klv_le
#print axioms FH.K9.Kvv_le
#print axioms FH.K9.Er1_le
#print axioms FH.K9.Er2_le
