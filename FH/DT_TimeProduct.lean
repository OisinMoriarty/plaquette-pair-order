/-
The convolution of two observed transfers is the integral over concatenated samples with a sum over the intermediate word.
-/
import FH.DT_PinsFree
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}
variable {R : Finset Site} {x y z : XR Q.sites}
variable {A B C : Finset ℝ}

def via (P : Params) (Φ : FHG.MPot) (Q : Box) (π : List Timed) (A B : Finset ℝ)
    (hs : Interior Q s) (x y : XR Q.sites) : Integrand :=
  fun M => ∑ z : XR Q.sites, link Q.t0 s Q.t1
    (sample P Φ (first Q hs) (before s π) A x z)
    (sample P Φ (last Q hs) (after s π) B z y) M

theorem via_mm {hs : Interior Q s} (hΦ : FHGR.U.PotOkM P.ε₀ Φ) :
    MM (via P Φ Q π A B hs x y) := by
  intro n ev
  refine Finset.measurable_sum _ (fun z _ => ?_)
  exact meas_link (sample_mm hΦ) (sample_mm hΦ) n ev

theorem via_eq (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ) :
    J Q.t0 Q.t1 (via P Φ Q π A B hs x y) =
      product (observed P Φ (first Q hs) (before s π) A)
        (observed P Φ (last Q hs) (after s π) B) x y := by
  unfold via product observed
  rw [Charge.J_sum _ (fun _ => meas_link (sample_mm hΦ) (sample_mm hΦ)),first_end,last_end]
  exact Finset.sum_congr rfl fun z _ => integrate_link hs.1.le hs.2.le (sample_mm hΦ) (sample_mm hΦ)

theorem low_section (ha : ∀ e ∈ L, a < e.1) (s : ℝ) :
    sectionM a s L = (early s L : Multiset Ev) := by
  rw [sectionM,Multiset.filter_coe]
  exact congrArg _ (List.filter_congr fun e he => by simp [window,ha e he])

theorem high_section (hb : ∀ e ∈ L, e.1 < b) (s : ℝ) :
    sectionM s b L = (late s L : Multiset Ev) := by
  rw [sectionM,Multiset.filter_coe]
  exact congrArg _ (List.filter_congr fun e he => by simp [window,hb e he])

theorem via_list (hs : Interior Q s) (h : Srt L) (p : ∀ e ∈ L, Q.t0 < e.1 ∧ e.1 < Q.t1) :
    via P Φ Q π A B hs x y L =
      ∑ z : XR Q.sites,
        kept P Φ (first Q hs) (before s π) A (early s L) x z *
        kept P Φ (last Q hs) (after s π) B (late s L) z y := by
  have h1 : Srt (early s L) := List.Pairwise.filter _ h
  have h2 : Srt (late s L) := List.Pairwise.filter _ h
  unfold via link
  exact Finset.sum_congr rfl fun z _ => by
    rw [low_section (fun e he => (p e he).1),high_section (fun e he => (p e he).2),
      sample_list h1,sample_list h2]

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.via_eq
#print axioms FH.DT.Temporal.via_list

