/-
H.8. The bare path has no exterior contribution. Its right-continuous
samples and the signed ordinary currents satisfy the interval identity on
a single full-measure set. Arbitrary prescribed marks leave exactly their
known proxy term, to be combined with the full vertices separately.
-/
import FH.C86B_Closed
import FH.C86B_Interface

open FH.PA FH.PB FH.R6 MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {G : Finset (MkB d J)}
  {ω : Hs d}

def bareB (ω : Hs d) (x : Pl d) (t : ℝ) : ℝ := (vl ω x t).n
def bareC (ω : Hs d) (e : HI.Link d) (t : ℝ) : ℝ :=
  ∑ i, if ω.2 i ≤ t then move (ω.1.2.2 i) e else 0

lemma bareB_right (ω : Hs d) (x : Pl d) (t : ℝ) :
    ∀ᶠ u in 𝓝[≥] t, bareB ω x u = bareB ω x t := by
  filter_upwards [vl_right ω x t] with u hu
  simp [bareB,hu]

lemma bareB_bound (ω : Hs d) (x : Pl d) (t : ℝ) : |bareB ω x t| ≤ 2 :=
  n_bd _

lemma bareB_integral (J : ℕ) (ω : Hs d) :
    (∑ x, ∫ t in (0:ℝ)..J, bareB ω x t) = ocR J ω (fun _ _ => True) := by
  simp [bareB,ocR]

theorem bareB_prefix (hc : Can J ω) (h : cls J ω) (x : Pl d) (u : ℝ) :
    bareB ω x u - bareB ω x 0 = ∑ i, if ω.2 i ≤ u then (dnx ω x i : ℝ) else 0 := by
  rcases le_or_gt 0 u with hu | hu
  · have e := vl_interval hc hu (x := x) (fits_of_cons h.1 fun _ _ => trivial)
    unfold bareB
    rw [← Int.cast_sub, e, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [(hc.tm i).1]
  · have h0 : vl ω x u = ω.1.2.1 x := vl_none fun i hi =>
      absurd ((hc.tm i).1.trans_le hi) (not_lt_of_ge hu.le)
    unfold bareB
    rw [h0,vl_zero hc,sub_self]
    exact (Finset.sum_eq_zero fun i _ => if_neg (not_le_of_gt (hu.trans (hc.tm i).1))).symm

theorem ClosedPath.markPrefix_eq (h : ClosedPath P G ω) (x : Pl d) (u : ℝ) :
    markPrefix G x u = ∑ i, if ω.2 i ≤ u then
        (if isMk (ω.1.2.2 i) then (dnx ω x i : ℝ) else 0) else 0 := by
  let f : ℝ × Ac d → ℤ := fun a => if a.1 ≤ u then R6.dA a.2 x else 0
  have he := (h.units.map f).sum_eq
  rw [sum_acs, unB_sum] at he
  unfold markPrefix unitTerm
  rw [← he, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f, dnx_eq]
  by_cases hj : ω.2 i ≤ u <;> by_cases hm : isMk (ω.1.2.2 i) = true <;> simp [hj,hm]

theorem ClosedPath.prefix (h : ClosedPath P G ω) (h₂ : 2 ≤ d) (g : HI.Site d → ℝ)
    (u : ℝ) :
    (∑ x, g x * (bareB ω (vP d x) u - bareB ω (vP d x) 0)) =
      (∑ i : HI.Link d, (g i.snd - g i.fst) * bareC ω i u) +
      ∑ x, g x * markPrefix G (vP d x) u := by
  simp only [bareB_prefix h.can h.closes, h.markPrefix_eq]
  exact selection_row h₂ h.can (fun i => ω.2 i ≤ u) (fun i _ => h.live i) g

theorem ClosedPath.row (h : ClosedPath P G ω) (h₂ : 2 ≤ d) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ x, g x * (bareB ω (vP d x) t - bareB ω (vP d x) s)) -
      (∑ i : HI.Link d, (g i.snd - g i.fst) * (bareC ω i t - bareC ω i s)) =
      ∑ x, g x * (markPrefix G (vP d x) t - markPrefix G (vP d x) s) := by
  have a := h.prefix h₂ g s
  have b := h.prefix h₂ g t
  simp only [mul_sub, Finset.sum_sub_distrib] at a b ⊢
  linarith

def Conserved (B : Pl d → ℝ → ℝ) (C : HI.Link d → ℝ → ℝ) : Prop :=
  ∀ (g : HI.Site d → ℝ) (s t : ℝ),
    (∑ x, g x * (B (vP d x) t - B (vP d x) s)) =
      ∑ i : HI.Link d, (g i.snd - g i.fst) * (C i t - C i s)

theorem Conserved.cell {B : Pl d → ℝ → ℝ} {C : HI.Link d → ℝ → ℝ}
    (h : Conserved B C) (k : ℕ) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ x, g x * (cellB B k x t - cellB B k x s)) =
      ∑ i : HI.Link d, (g i.snd - g i.fst) * (cellC C k i t - cellC C k i s) := by
  simpa only [cellB,cellC,sub_sub_sub_cancel_right] using h g (k+s) (k+t)

theorem Conserved.total {B : Pl d → ℝ → ℝ} {C : HI.Link d → ℝ → ℝ}
    (h : Conserved B C) (s t : ℝ) : (∑ x, B x t) = ∑ x, B x s := by
  have a := h (fun _ => 1) s t
  simp only [sub_self,zero_mul,one_mul,Finset.sum_const_zero,
    Finset.sum_sub_distrib, sub_eq_zero] at a
  simpa only [Equiv.sum_comp (vP d) (fun x => B x t),
    Equiv.sum_comp (vP d) (fun x => B x s)] using a

/-- Uniform in both real times, before inserting any potential density. -/
theorem bare_balance (P : Params) (J : ℕ) [NeZero J] (h₂ : 2 ≤ d) :
    ∀ᵐ γ : HB d J ∂muB P J 0 ∅, Conserved (bareB γ.1) (bareC γ.1) := by
  filter_upwards [closed_muB P (∅ : Finset (MkB d J))] with γ h
  intro g s t
  simpa [markPrefix,sub_eq_zero] using h.row h₂ g s t

theorem bare_ac (h₂ : 2 ≤ d) {ν : Measure (HB d J)} (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ : HB d J ∂ν, Conserved (bareB γ.1) (bareC γ.1) :=
  hν.ae_le (bare_balance P J h₂)

theorem bare_withDensity (P : Params) (h₂ : 2 ≤ d) (w : HB d J → ℝ≥0∞) :
    ∀ᵐ γ : HB d J ∂(muB P J 0 ∅).withDensity w, Conserved (bareB γ.1) (bareC γ.1) :=
  bare_ac h₂ (withDensity_absolutelyContinuous _ _)

end FH.C86B
#print axioms FH.C86B.bareB_right
#print axioms FH.C86B.bareB_bound
#print axioms FH.C86B.bareB_integral
#print axioms FH.C86B.bareB_prefix
#print axioms FH.C86B.ClosedPath.markPrefix_eq
#print axioms FH.C86B.ClosedPath.prefix
#print axioms FH.C86B.ClosedPath.row
#print axioms FH.C86B.Conserved.cell
#print axioms FH.C86B.Conserved.total
#print axioms FH.C86B.bare_balance
#print axioms FH.C86B.bare_ac
#print axioms FH.C86B.bare_withDensity
