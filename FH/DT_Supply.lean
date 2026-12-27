/-
Uniform supply of the cubic kernel bound under the same P4, Pfx and support / pressure hypotheses used for periodic D.2.
-/
import FH.DT_UnitBox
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

open FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {Az : PriorPreds} {G : State → ℕ → Prop}
variable {Ok : State → ℝ → Prop} {D C₁ C₂ Cb q e : ℝ}

structure Supply (z : State) (m : ℕ) (Φ : FHG.MPot) (str C q e : ℝ) : Prop where
  ref : ∃ Ψ, FH.KQ.Sup z Ψ
  eps : z.P.ε₀ ≤ 1
  pf : PrefixOn z m Φ C
  cubic : Cubic z m str q e

def Supplies (Az : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Φp : State → ℕ → FHG.MPot) : Prop :=
  ∃ C q e : ℝ, 0 ≤ q ∧ 0 ≤ e ∧ 0 ≤ c.str ∧
  ∃ m₀ : ℕ, ∀ z D, SOk P₀ c z → SPrior_D Az c z D → Tori G c z D →
    ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → 0 < m → (m:ℝ) ≤ (1 - c.cgap) * D →
      Supply z m (Φp z m) c.str C q e

set_option maxHeartbeats 500000 in
theorem supplies [FHGR.U.Item3]
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 Az P₀ c (fun _ _ => True) C₁ C₂)
    (pfx : FH.KQ.Pfx P₀ c Ok Φp)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ z D, SOk P₀ c z → SPrior_D Az c z D → Tori G c z D →
      D₁ ≤ D → (∃ Ψ, FH.KQ.Sup z Ψ) ∧ FH.F4.PTie z.P cp)
    (hok : ∀ z D, SOk P₀ c z → Tori G c z D → Ok z D) :
    Supplies Az G P₀ c Φp := by
  obtain ⟨cp,hcp,D₁,hsup'⟩ := hsup
  obtain ⟨N,hn⟩ := exists_nat_gt D₁
  obtain ⟨Cpx,m₀,pf⟩ := pfx
  obtain ⟨Cb,-,hF⟩ := FH.F4.f8_of (P₀:=P₀)
  let O := fun z D => SOk P₀ c z ∧ SPrior_D Az c z D ∧ Tori G c z D ∧ D₁ ≤ D
  obtain ⟨C,hf⟩ := hF c O cp hμ hcp
    (fun z D _ h => (hsup' z D h.1 h.2.1 h.2.2.1 h.2.2.2).1)
    (fun z D _ h => (hsup' z D h.1 h.2.1 h.2.2.1 h.2.2.2).2) Cb le_rfl
  let q := max C₁ Cb
  let U := FH.R8.unitC P₀ c q (FH.R8.blockC C C₂)
  refine ⟨Cpx,|q + 4*U|,|U| + |FH.KQ.Kb P₀.τ c.cμ| + |c.Mp|,abs_nonneg _,by positivity,h0,
    max m₀ N,fun z D hs pri ht m hm0 hd hm ml => ?_⟩
  obtain ⟨hm1,hm2⟩ := max_le_iff.1 hm0
  have md : (m:ℝ) ≤ D := by
    obtain ⟨hg,hg'⟩ := hs.d1.gap
    have d : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ml) (by linarith)
    linarith [mul_pos hg d]
  have d1 : D₁ ≤ D := hn.le.trans (le_trans (by exact_mod_cast hm2) md)
  obtain ⟨Ψ,hΨ⟩ := (hsup' z D hs pri ht d1).1
  have hO : O z D := ⟨hs,pri,ht,d1⟩
  have he : z.P.ε₀ ≤ 1 := (le_mul_of_one_le_right hs.eps pri.df).trans pri.e1
  exact ⟨⟨Ψ,hΨ⟩,he,pf z D hs.toStateOk (hok z D hs ht) m hm1 hd ml,
    unit_box hs.toStateOk hΨ (shifted hs.toStateOk pri hΨ h0 h16 ml md p4 (hf z D hs.toStateOk hO))⟩

end Partition
end FH.DT
#print axioms FH.DT.Partition.supplies

