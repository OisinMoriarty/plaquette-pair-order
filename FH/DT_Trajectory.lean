/-
Evolving the comparison function under prescribed actions. A prescribed action need only preserve its value on the word.
-/
import FH.DT_Supersolution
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

namespace Probe
open Classical FH.F4 FH.BR
variable {X ι : Type} [Fintype X] [DecidableEq X]
variable {v : X → ℝ} {I : Finset ι} {k : ι → ℝ} {m : ι → X → Option X}
variable {r s t T : ℝ}

variable {R : Finset Site} {a b : ℝ} {P : Params} {Q : Box} {W : Word} {σ ρ : XR R} {x y : Site}


def Neutral (A : XR R → ℝ) (q : Timed) : Prop :=
  ∀ σ ρ, stR R q.us σ = some ρ → A σ = A ρ

theorem propagate {V : Word → ℝ} {k : FreeEvent → ℝ} {A : XR R → ℝ}
    (hk : ∀ e, 0 ≤ k e)
    (h : Upper (fun σ => V (exw R σ)) (evs R) k (fun e => stR R e.units) A T)
    {f : Eu (XR R)} (hf : ∀ x, f x ≤ 1) :
    ∀ (π : List Timed) (a : ℝ), So π → (∀ q ∈ π, a ≤ q.t ∧ q.t ≤ b ∧ Neutral A q) →
      a ≤ b → b-a ≤ T → ∀ σ, FF R V k b f π a σ ≤ envelope A (b-a) σ
  | [], a, _, _, hab, hT, σ => by
    rw [FF]
    have t := transport (fun e _ => hk e) h le_rfl (sub_nonneg.2 hab) hT f
      (fun x => by simpa [envelope] using hf x) σ
    rwa [sub_zero] at t
  | q :: π, a, so, hq, hab, hT, σ => by
    obtain ⟨s1,s2⟩ := List.pairwise_cons.1 so
    obtain ⟨h1,h2,h3⟩ := hq q List.mem_cons_self
    have v := propagate hk h hf π q.t s2
      (fun p hp => ⟨s1 p hp,(hq p (List.mem_cons_of_mem _ hp)).2⟩) h2 (by linarith)
    rw [FF,show q.t - a = b-a-(b-q.t) by ring]
    refine transport (fun e _ => hk e) h (sub_nonneg.2 h2) (by linarith) hT _ ?_ σ
    intro ρ
    rw [ua_ap]
    cases u : stR R q.us ρ with
    | none => exact (Real.exp_pos _).le
    | some y =>
      refine (v y).trans (le_of_eq ?_)
      simp only [envelope,h3 _ _ u,PiLp.toLp_apply]

theorem untouched {us : List Unit1} {w w' : Word} (h : runUnits us w = some w')
    (hx : ∀ u ∈ us, u.x ≠ x) : w' x = w x := by
  induction us generalizing w with
  | nil => simpa [runUnits] using congrArg (Option.map (fun v : Word => v x)) h.symm
  | cons u us ih =>
    rw [runUnits,Unit1.app] at h
    split_ifs at h
    · rw [ih h (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
      exact Function.update_of_ne (hx u List.mem_cons_self).symm _ _
    · simp at h

theorem same {us : List Unit1} (h : stR R us σ = some ρ) (hx : x ∈ R)
    (hux : ∀ u ∈ us, u.x ≠ x) : exw R ρ x = exw R σ x := by
  unfold stR at h
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.1 h
  simpa [exw,rsw,hx] using untouched hw hux

end Probe
end FH.DT
#print axioms FH.DT.Probe.propagate

