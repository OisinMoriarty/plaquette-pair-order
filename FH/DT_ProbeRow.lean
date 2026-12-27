/-
Open kernel summed over end words, starting from an alternating word with arbitrary prescribed actions in the lateral strip.
-/
import FH.DT_Alternating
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
variable {E : Finset Site} {d : Bool} {A B C D : Letter} {u : Timed}

variable {Ψ : History → ℝ} {K : ℝ} {π : List Timed}

def basis (R : Finset Site) (σ : XR R) := dl (R:=R) (exw R σ)

theorem basis_apply (σ ρ : XR R) : basis R σ ρ = if ρ = σ then 1 else 0 := by
  change (if ρ = rsw R (exw R σ) then (1:ℝ) else 0) = _
  rw [rs_ex]

theorem projections (ρ : XR R) : (∑ σ : XR R, basis R σ) ρ = 1 := by
  change cd ρ (∑ σ : XR R, basis R σ) = _
  rw [map_sum]
  change (∑ σ : XR R, basis R σ ρ) = _
  simp [basis_apply]

def fee (P : Params) (R E : Finset Site) : ℝ :=
  diag P R + speed P.τ * E.card

theorem end_sum (P : Params) (σ : XR R)
    (hw : Squares.frozen R (exw R σ)) (a b : ℝ) (hab : a ≤ b)
    (ht : b-a ≤ span P.τ)
    (hp : ∀ q ∈ π, a ≤ q.t ∧ q.t ≤ b ∧ ∀ u ∈ q.us, u.x ∈ E) :
    ∑ ρ, FF R (vE P 0 R) (kE P 0 0 R) b (basis R ρ) (chron π) a σ ≤
      Real.exp (fee P R E * (b-a)) := by
  have h := propagate (kE_nn le_rfl 0 R) (upper hw P E)
    (f:=∑ ρ, basis R ρ) (fun x => (projections x).le) (chron π) a (R4.chron_le _) (b:=b)
    (fun q hq => by
      obtain ⟨l,u,p⟩ := hp q ((R4.chron_perm _).mem_iff.1 hq)
      exact ⟨l,u,neutral p _ _⟩) hab ht σ
  obtain ⟨L,hL⟩ := FF_lin (R:=R) (vE P 0 R) (kE P 0 0 R) (b:=b) (chron π) a
  have k : scar E (exw R σ) σ ⊆ E := by
    intro x hx
    exact (Finset.mem_filter.1 hx).2.resolve_right (not_not.2 rfl)
  simp only [hL,map_sum] at h ⊢
  have u : charge P E (exw R σ) σ ≤ fee P R E := by
    unfold charge fee
    have := speed_pos P
    gcongr
  suffices (∑ ρ, L (basis R ρ) σ) = (∑ ρ, L (basis R ρ)) σ by
    rw [this]
    exact h.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u (sub_nonneg.2 hab)))
  exact (map_sum (cd σ) _ _).symm

theorem kernel_row (P : Params) {σ : XR Q.sites}
    (hw : Squares.frozen Q.sites (exw Q.sites σ))
    (ht : Q.len ≤ span P.τ)
    (hs : E ⊆ Q.sites)
    (hp : ∀ q ∈ π, Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 ∧ ∀ u ∈ q.us, u.x ∈ E)
    (hK : ∀ h, Ψ h ≤ K) :
    ∑ ρ, kernel P 0 0 Ψ Q (exw Q.sites σ) (exw Q.sites ρ) π ≤
      er (Real.exp (K + fee P Q.sites E * Q.len)) := by
  let z := fun ρ => FF Q.sites (vE P 0 Q.sites) (kE P 0 0 Q.sites) Q.t1 (basis Q.sites ρ) (chron π) Q.t0 σ
  have l : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have e : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  have n : ∀ ρ, 0 ≤ z ρ := fun ρ => FF_nn _ _ (kE_nn le_rfl 0 Q.sites) (dl_nn _)
    (chron π) _ (R4.chron_le _) (fun q hq => by
      obtain ⟨a,b,-⟩ := hp q ((R4.chron_perm _).mem_iff.1 hq)
      exact ⟨a,b⟩) l _
  refine le_trans (b:=∑ ρ, er (Real.exp K * z ρ)) (Finset.sum_le_sum fun ρ _ => ?_) ?_
  · have p := kernel_FF (P:=P) (g:=0) (b:=0) (Ψ:=Ψ) (Q:=Q)
      (w:=exw Q.sites σ) (w':=exw Q.sites ρ) (pres:=π) le_rfl
      (fun q hq => ⟨fun u hu => hs ((hp q hq).2.2 u hu),(hp q hq).1,(hp q hq).2.1⟩)
      (K:=K) (fun _ _ _ _ _ => hK _)
    simp only [Pi.zero_apply,zero_mul,sub_zero] at p
    rw [FH.F4.rs_ex σ] at p
    exact p
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (Real.exp_pos _).le (n x)),
        ← Finset.mul_sum, Real.exp_add]
    have a := end_sum P σ hw _ _ l (e.trans_le ht) hp
    rw [e] at a
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)

end Probe
end FH.DT
#print axioms FH.DT.Probe.kernel_row

