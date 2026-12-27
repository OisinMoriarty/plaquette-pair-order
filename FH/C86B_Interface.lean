/-
H.8. A shared interface for the conditional numerator and denominator.
A constant row determines the total density, even on the part of a wrapping
cube before the lower face in the chosen copy of [0,J].
-/
import FH.C86B_Ordinary

open MeasureTheory FH.PA FH.PB FH.R6
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {e : ExB d J}
  {B : Pl d → ℝ → ℝ} {C : HI.Link d → ℝ → ℝ}

/-- A first-order boundary law in interval coordinates. There is no
division by any weight. A zero numerator is allowed. -/
def Balance (Q : Box) (e : ExB d J) (B : Pl d → ℝ → ℝ) (C : HI.Link d → ℝ → ℝ) : Prop :=
  ∀ (g : HI.Site d → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ J →
    (∑ x, g x * (B (vP d x) t - B (vP d x) s)) -
      (∑ i : HI.Link d, (g i.snd - g i.fst) * (C i t - C i s)) = wallTerm Q e g s t

/-- This definition includes t = 1 and excludes a jump at the left endpoint. -/
def cellB (B : Pl d → ℝ → ℝ) (k : ℕ) (x : HI.Site d) (t : ℝ) : ℝ :=
  B (vP d x) (k+t)

def cellC (C : HI.Link d → ℝ → ℝ) (k : ℕ) (i : HI.Link d) (t : ℝ) : ℝ :=
  C i (k+t) - C i k

omit [NeZero J] in
lemma times {k : ℕ} (hk : k < J) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    0 ≤ (k : ℝ) + s ∧ (k : ℝ) + s ≤ k + t ∧ (k : ℝ) + t ≤ J := by
  have hj : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
  exact ⟨add_nonneg (Nat.cast_nonneg _) hs, add_le_add_left hst _, (add_le_add_left ht _).trans hj⟩

omit [NeZero J] in
/-- Uniform in k, in the two times and in the spatial row. -/
theorem Balance.cell (h : Balance Q e B C) {k : ℕ} (hk : k < J)
    (g : HI.Site d → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∑ x, g x * (cellB B k x t - cellB B k x s)) -
      (∑ i : HI.Link d, (g i.snd - g i.fst) * (cellC C k i t - cellC C k i s)) =
      wallTerm Q e g (k + s) (k + t) := by
  obtain ⟨a,b,c⟩ := times hk hs hst ht
  simpa only [cellB, cellC, sub_sub_sub_cancel_right] using h g _ _ a b c

omit [NeZero J] in
theorem Balance.total (h : Balance Q e B C) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ J) :
    (∑ x, B x t) - (∑ x, B x s) =
    (∑ x, boundary Q e x t) - (∑ x, boundary Q e x s) := by
  have a := h (fun _ => 1) s t hs hst ht
  simp only [wallTerm, sub_self, zero_mul, one_mul, Finset.sum_const_zero,
    sub_zero, Finset.sum_sub_distrib] at a
  simpa only [Equiv.sum_comp (vP d) (fun x => B x t),
    Equiv.sum_comp (vP d) (fun x => B x s),
    Equiv.sum_comp (vP d) (fun x => boundary Q e x t),
    Equiv.sum_comp (vP d) (fun x => boundary Q e x s)] using a

/-- The empty value at the lower time face fixes the additive constant. -/
theorem Balance.sample (h : Balance Q e B C)
    (h₀ : ∀ x, B x (md J Q.t0) = 0) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ J) :
    (∑ x, B x t) = exterior Q e t := by
  have a := md_pos (J := J) Q.t0
  unfold exterior
  rw [Finset.sum_sub_distrib]
  rcases le_total (md J Q.t0) t with hst | hst
  · simpa only [h₀, Finset.sum_const_zero, sub_zero] using h.total _ _ a.1 hst ht'
  · have r := h.total _ _ ht hst a.2.le
    simp only [h₀, Finset.sum_const_zero] at r
    linarith

omit [NeZero J] [NeZero d] in
lemma cube_size (Q : CbB d J) : 2 ≤ d := by
  have h1 := Q.2.2.1
  have h2 := Q.2.2.2.1
  have h : (2 : ℝ) ≤ d := by linarith
  exact_mod_cast h

/-- The unmarked denominator. No record is presumed admissible or of positive
mass. The same boundary function will occur in the marked formula. -/
theorem empty_balance (P : Params) (Q : CbB d J) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q.1 ∅ e,
      Balance Q.1 e (proxy Q.1 J γ.1) (freeC Q.1 J γ.1) := by
  have hG : ∀ z ∈ (∅ : Finset (MkB d J)), 0 < dep Q.1 z.cell := by simp
  filter_upwards [on_kernel P hG e] with γ h
  intro g s t hs hst ht
  simpa [markPrefix] using h.proxy_row (cube_size Q) (cb_len Q) g s t hs hst ht

theorem empty_sample (P : Params) (Q : CbB d J) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q.1 ∅ e, ∀ t : ℝ, 0 ≤ t → t ≤ J →
      (∑ x, proxy Q.1 J γ.1 x t) = exterior Q.1 e t := by
  filter_upwards [empty_balance P Q e] with γ h
  exact h.sample (fun _ => by simp [proxy,lower_out (cb_len Q)])

end FH.C86B
#print axioms FH.C86B.times
#print axioms FH.C86B.Balance.cell
#print axioms FH.C86B.Balance.total
#print axioms FH.C86B.Balance.sample
#print axioms FH.C86B.cube_size
#print axioms FH.C86B.empty_balance
#print axioms FH.C86B.empty_sample
