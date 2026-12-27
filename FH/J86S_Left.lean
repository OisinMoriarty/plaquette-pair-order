/-
The left version in HR.Path must actually be a left limit.
The convention (s,t] keeps each ordinary event in one cell, including
the right endpoint. A second estimate allows adjacent cells for
seam or mollified samples and costs at most three on the squared budget.
-/
import FH.J86S_H19First
open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {g : Index Q → Q.Ω → ℝ}

def Rleft (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (z : Index Q) (t : ℝ) (ω : Q.Ω) : ℝ :=
  ∑ x, f z.1 x * Q.Bl x z.2 t ω - d z.1

/-- The limit is required simultaneously, since a time depending on
the history can hit a jump. No assertion about t=0 is made. -/
def LeftVersion (Q : HR.Path L) : Prop :=
  ∀ᵐ ω ∂Q.ℙ, ∀ (k : Fin Q.J) (x : HI.Site L) (t : ℝ), 0 < t → t ≤ 1 →
    Tendsto (fun s => Q.B x k s ω) (𝓝[<] t) (𝓝 (Q.Bl x k t ω))

theorem mid_eq (z : Index Q) (t : ℝ) (ω : Q.Ω) :
    Rmid Q f d z.1 z.2 t ω = (Rt Q f d z.1 z.2 t ω + Rleft Q f d z t ω) / 2 := by
  unfold Rmid Rt Rleft
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

theorem abs_mid {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) : |(a+b)/2| ≤ r := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_add_le a b).trans (by linarith))

theorem Control.left (h : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ∀ (z : Index Q) (t : ℝ), 0 < t → t ≤ 1 →
      |Rleft Q f d z t ω| ≤ g z ω := by
  filter_upwards [h.dom, hl] with ω hw hu
  intro z t ht ht'
  have hlim : Tendsto (fun s => Rt Q f d z.1 z.2 s ω)
      (𝓝[<] t) (𝓝 (Rleft Q f d z t ω)) := by
    unfold Rt Rleft
    refine Tendsto.sub ?_ tendsto_const_nhds
    exact tendsto_finset_sum (f := fun x s => f z.1 x * Q.B x z.2 s ω)
      (a := fun x => f z.1 x * Q.Bl x z.2 t ω) Finset.univ
      fun x _ => (hu z.2 x t ht ht').const_mul _
  apply le_of_tendsto hlim.abs
  filter_upwards [Ico_mem_nhdsLT ht] with s hs
  exact hw z s hs.1 (hs.2.le.trans ht')

/-- At half-open-cell events the same majorant suffices. -/
theorem Control.mid (h : Control Q f d g) (hl : LeftVersion Q) :
    ∀ᵐ ω ∂Q.ℙ, ∀ (z : Index Q) (t : ℝ), 0 < t → t ≤ 1 →
      |Rmid Q f d z.1 z.2 t ω| ≤ g z ω := by
  filter_upwards [h.dom,h.left hl] with ω hw hv
  intro z t ht ht'
  rw [mid_eq (z := z)]
  exact abs_mid (hw z t ht.le ht') (hv z t ht ht')

/-- A permutation of cell indices fixes the oriented link. Cyclic
shifts by −1 and +1 are the intended choices. -/
def shift (Q : HR.Path L) (σ : Equiv.Perm (Fin Q.J)) : Equiv.Perm (Index Q) :=
  Equiv.prodCongr (Equiv.refl _) σ

/-- Padded envelope for two neighboring cells. -/
def pad (Q : HR.Path L) (σ τ : Equiv.Perm (Fin Q.J))
    (g : Index Q → Q.Ω → ℝ) (z : Index Q) (ω : Q.Ω) : ℝ :=
  Real.sqrt (g z ω ^ 2 + g (shift Q σ z) ω ^ 2 + g (shift Q τ z) ω ^ 2)

variable (σ τ : Equiv.Perm (Fin Q.J))

omit [NeZero L] in
theorem pad_sq (g : Index Q → Q.Ω → ℝ) (z : Index Q) (ω : Q.Ω) :
    pad Q σ τ g z ω ^ 2 =
      g z ω ^ 2 + g (shift Q σ z) ω ^ 2 + g (shift Q τ z) ω ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [NeZero L] in
theorem pad_dom (g : Index Q → Q.Ω → ℝ) (z : Index Q) (ω : Q.Ω) :
    g z ω ≤ pad Q σ τ g z ω ∧
    g (shift Q σ z) ω ≤ pad Q σ τ g z ω ∧
    g (shift Q τ z) ω ≤ pad Q σ τ g z ω := by
  unfold pad
  refine ⟨Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_⟩
  all_goals linarith only [sq_nonneg (g z ω), sq_nonneg (g (shift Q σ z) ω),
    sq_nonneg (g (shift Q τ z) ω)]

theorem Control.padded (h : Control Q f d g) : Control Q f d (pad Q σ τ g) := by
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro z
    simp_rw [pad_sq]
    exact ((h.int z).add (h.int (shift Q σ z))).add (h.int (shift Q τ z))
  · filter_upwards [h.dom] with ω hw
    exact fun z t ht ht' => (hw z t ht ht').trans (pad_dom σ τ g z ω).1

theorem Control.pad_budget (h : Control Q f d g) :
    budget Q (pad Q σ τ g) = 3 * budget Q g := by
  let E : Index Q → ℝ := fun z => ∫ ω, g z ω ^ 2 ∂Q.ℙ
  have aux : ∀ z, (∫ ω, pad Q σ τ g z ω ^ 2 ∂Q.ℙ) =
      E z + E (shift Q σ z) + E (shift Q τ z) := by
    intro z
    simp_rw [pad_sq]
    have hi : Integrable (fun ω => g z ω ^ 2 + g (shift Q σ z) ω ^ 2) Q.ℙ :=
      (h.int z).add (h.int (shift Q σ z))
    rw [integral_add hi (h.int (shift Q τ z)),
        integral_add (h.int z) (h.int (shift Q σ z))]
  unfold budget
  rw [Finset.sum_congr rfl fun z _ => aux z, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp (shift Q σ) E, Equiv.sum_comp (shift Q τ) E]
  unfold E
  ring

/-- Optional seam condition. If the zero time belongs to a cell in a
closed-cell sampling convention, the left value is the previous
cell's left value at 1. -/
def Seam (Q : HR.Path L) (σ : Equiv.Perm (Fin Q.J)) : Prop :=
  ∀ᵐ ω ∂Q.ℙ, ∀ (k : Fin Q.J) (x : HI.Site L), Q.Bl x k 0 ω = Q.Bl x (σ k) 1 ω

theorem Control.mid_closed (h : Control Q f d g) (hl : LeftVersion Q)
    (hs : Seam Q σ) :
    ∀ᵐ ω ∂Q.ℙ, ∀ (z : Index Q) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |Rmid Q f d z.1 z.2 t ω| ≤ pad Q σ τ g z ω := by
  filter_upwards [h.dom, h.left hl, hs, h.mid hl] with ω hw hv hω hm
  intro z t ht ht'
  obtain ⟨h0, hp, -⟩ := pad_dom σ τ g z ω
  rcases ht.eq_or_lt with he | hpos
  · subst t
    rw [mid_eq (z := z)]
    apply abs_mid ((hw z 0 le_rfl ht').trans h0)
    have eq : Rleft Q f d z 0 ω = Rleft Q f d (shift Q σ z) 1 ω := by
      unfold Rleft
      simp_rw [hω]
      rfl
    rw [eq]
    exact (hv (shift Q σ z) 1 zero_lt_one le_rfl).trans hp
  · exact (hm z t hpos ht').trans h0

end FH.J86S
#print axioms FH.J86S.mid_eq
#print axioms FH.J86S.abs_mid
#print axioms FH.J86S.Control.left
#print axioms FH.J86S.Control.mid
#print axioms FH.J86S.pad_sq
#print axioms FH.J86S.pad_dom
#print axioms FH.J86S.Control.padded
#print axioms FH.J86S.Control.pad_budget
#print axioms FH.J86S.Control.mid_closed
