/-
Reading the exclusion, miss and residual factors in the 32R footprint.
-/
import FH.Clip_NP_Inset_Ratio
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

variable (r : Context mG Ki ok agree c C₅ R₀ S j U F)
include r
local notation "RR" => c.Rj R₀ j
local notation "WW" => (2 ^ j : ℕ)

variable {i : F.ι} {n : ℕ} {q : Tr M n} {ω ν : M.Hist} {x : M.Pt} {Q : M.Cb}

theorem Context.large (hi : Elig WW (F.lab i)) :
    (F.lab i).S ⊆ M.B (F.lab i).anchor (32*RR) :=
  (r.sml hi).trans (r.raw.bgeo.mono _ _ _ (by linarith [r.pos]))

theorem Context.res (h : TC M x RR Q)
    (hn : ν ∈ S) (ha : agree (M.B x (32*RR)) ω ν) (G : ML M) (y : Fld) :
    resF U F RR WW j Q y ω G = resF U F RR WW j Q y ν G := by
  have h1 := Rj1 r.hc r.h1 j
  have he : (Vpot U F RR WW j).on (M.cells Q) y ω G =
      (Vpot U F RR WW j).on (M.cells Q) y ν G := by
    unfold Pot.on
    refine tsum_congr fun a => ?_
    split_ifs with z
    · rfl
    refine r.vlocal a _ _ hn (r.mono ?_ ha) G y
    intro v hv
    obtain ⟨w,h2,h3⟩ := Finset.not_disjoint_iff.mp z
    have d := dist_ball r.raw (x:=w) (y:=v) (a:=(F.lab a.1).anchor)
      (show 0 ≤ 4*RR by linarith) h2 hv
    exact r.raw.bgeo.mono _ _ _ (by linarith)
      (r.raw.gx.col x _ _ w v (by linarith) (by linarith) (h.sub h3) d)
  unfold resF
  rw [he]

theorem Context.admit (h : TC M x RR Q)
    (ha : agree (M.B x (32*RR)) ω ν) (G : ML M) :
    M.I g Q ω G = M.I g Q ν G := by
  have sub := h.sub.trans (r.raw.bgeo.mono x (2*RR) (32*RR) (by linarith [r.pos]))
  have e := r.raw.loc Q _ (ω,G) (ν,G) sub ⟨ha,rfl⟩
  dsimp only at e
  unfold PM.I
  rw [e]

theorem Context.fail (h : TCl x RR q)
    (ha : agree (M.B x (32*RR)) ω ν) (G : ML M) :
    M.fail g q ω G = M.fail g q ν G := by
  unfold PM.fail
  have e (i) := r.raw.loc _ _ (ω,G) (ν,G)
    ((h i).sub.trans (r.raw.bgeo.mono x (2*RR) (32*RR) (by linarith [r.pos]))) ⟨ha,rfl⟩
  dsimp only at e
  simp only [e]

theorem Context.first (h : TCl x RR q)
    (ha : agree (M.B x (32*RR)) ω ν) (G : ML M) (l : Fin n) :
    ((M.I g (q.2 l) ω G : ℝ) : ℂ) * (∏ i ∈ Finset.univ.filter (· < l),
      ((1 - M.I g (q.2 i) ω G : ℝ) : ℂ)) =
    ((M.I g (q.2 l) ν G : ℝ) : ℂ) * (∏ i ∈ Finset.univ.filter (· < l),
      ((1 - M.I g (q.2 i) ν G : ℝ) : ℂ)) := by
  simp only [fun i => r.admit (h i) ha G]

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.Context.res
