/-
The common exterior contribution for pmC. Mark defects are paired with
the signed successful-site units occurring in the actual marked kernel.
-/
import FH.C86P_Markers
import FH.C86B_Interface

open MeasureTheory Filter FH.C FH.PA FH.PB FH.R6 FH.HI FH.C86B
noncomputable section
namespace FH.C86P.Physical
open Cube Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {k : ℕ} {P : Params} {hor : Bool}

def micro (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) (k : ℕ) :
    Law (pmC d J P hor) (HI.Site d) (Link d) where
  proxy Q _ γ _ := (cellB (proxy Q.1 J γ.1) k, cellC (freeC Q.1 J γ.1) k)
  wall Q e g s t := wallTerm Q.1 e g (k+s) (k+t)

def markerRow (k : ℕ) (z : MkB d J) : Boundary (HI.Site d) :=
  fun g s t => ∑ x, g x *
    ((unitTerm (vP d x) (k+t) z : ℝ) - (unitTerm (vP d x) (k+s) z : ℝ))

omit [NeZero J] in
theorem marker_sum (G : Finset (MkB d J)) (k : ℕ) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ z ∈ G, markerRow k z g s t) =
    ∑ x, g x * (markPrefix G (vP d x) (k+t) - markPrefix G (vP d x) (k+s)) := by
  unfold markerRow markPrefix
  rw [Finset.sum_comm]
  simp only [Int.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]

local notation "𝕄" => pmC d J P hor
local notation "ℍ" => micro d J P hor k

theorem unmarked_wall (hk : k < J)
    (Q : CbB d J) (e : ExB d J) :
    ∀ᵐ γ ∂(𝕄).ker 0 Q ∅ e,
      CellLaw Link.fst Link.snd ((ℍ).proxy Q e γ ∅) ((ℍ).wall Q e) := by
  filter_upwards [empty_balance P Q e] with γ h
  exact h.cell hk

theorem proxy_wall (hk : k < J) {Q : CbB d J} {e : ExB d J}
    {G : Finset (MkB d J)} {γ : HB d J} (h : C86B.On P Q.1 G e γ.1) :
    CellLaw Link.fst Link.snd ((ℍ).proxy Q e γ G)
      (fun g s t => (ℍ).wall Q e g s t + ∑ z ∈ G, markerRow k z g s t) := by
  intro g s t hs hst ht
  obtain ⟨a,b,c⟩ := times hk hs hst ht
  simp only [marker_sum]
  simpa only [micro, defect, cellB, cellC, sub_sub_sub_cancel_right] using
    h.proxy_row (cube_size Q) (cb_len Q) g (k+s) (k+t) a b c

set_option Elab.async false in
set_option maxHeartbeats 1200000 in
theorem marked_wall {L : Label (pmC d J P hor) 0} {A : Coef (HI.Site d) (Link d) L}
    (hk : k < J) {Q : CbB d J} (e : ExB d J)
    (hc : Contained L) (hd : ∀ x ∈ L.S, 0 < (𝕄).depth Q x)
    (ha : Coef.Cancels Link.fst Link.snd (markerRow (d := d) (J := J) k) A) (θ : L.Θ) :
    ∀ᵐ γ ∂(𝕄).ker 0 Q (L.marks θ.1) e,
      (A.val γ (L.marks θ.1) θ.1 θ.2).base ≠ 0 →
      CellLaw Link.fst Link.snd
        ((ℍ).proxy Q e γ (L.marks θ.1) + A.mark γ (L.marks θ.1) θ.1 θ.2)
        ((ℍ).wall Q e) := by
  have hg : ∀ z ∈ (L.marks θ.1 : Finset (MkB d J)), 0 < dep Q.1 z.cell :=
    fun z hz => hd _ (hc θ.1 z hz)
  filter_upwards [on_kernel P hg e] with γ h
  intro hn g s t hs hst ht
  have hi : InternalMarks 𝕄 (L.marks θ.1) := fun z hz => not_not_intro (h.source z hz)
  rw [defect_add, ha _ _ _ _ hn hi g s t hs hst ht,
    proxy_wall (hor := hor) hk (Q := Q) (γ := γ) h g s t hs hst ht]
  exact add_neg_cancel_right _ _

#print axioms marker_sum
#print axioms unmarked_wall
#print axioms proxy_wall
#print axioms marked_wall
end FH.C86P.Physical

