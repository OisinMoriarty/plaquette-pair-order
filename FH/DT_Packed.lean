/-
D.9 from two zero-field bounds on ordinary mesh observables. The hypotheses no longer involve the cut, the placement offset or face traces.
-/
import FH.DT_IceMix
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
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {Φp : State → ℕ → FHG.MPot} {Ok : State → ℝ → Prop}
variable {rk : RankRule} {X : Fixd} {Cp : ℝ}

open Squares

def BoxLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C > 0, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ (m : ℕ) [NeZero m], m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ t ∈ Set.Ico 0 (Net.dt m (Net.binsT m)),
      Net.Energy S.P (Ψ S) m C t ∧ Net.Checkers S.P (Ψ S) m C t

set_option maxHeartbeats 750000 in
theorem tiles_of_packed
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : BoxLaw A G14 P₀ c (tor Φp)) : D9Tiles A G14 P₀ c O (tor Φp) := by
  obtain ⟨C,hC,M,z⟩ := hz
  obtain ⟨C₃,U,m₁,u⟩ := pu
  obtain ⟨R,hR⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  refine ⟨4*|C₃|,fun C₂ => ⟨1872 * price C U * (2 + Net.geom P₀.σ) * Net.norm,((max M (max m₁ (max R m₀)):ℕ):ℝ),?_⟩⟩
  intro S D hs pr t m hm hd hb hl w hw A' a1 a2 low o ok
  have k : max M (max m₁ (max R m₀)) ≤ m := by exact_mod_cast hb
  obtain ⟨hM,h₁,hR',h₀⟩ := by simpa only [max_le_iff] using k
  have v : 0 ≤ V3_D.sq w := by unfold V3_D.sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : 0 ≤ A' := le_trans (le_add_of_nonneg_of_le (by positivity) (by positivity)) a1
  have ms : MeasT (tor Φp S) m := tor_meas (p S D hs.toStateOk (ho S D hs t) m h₀ hd hl).1.toPotOkM
  have sr := hR m hR' S hs.toStateOk
  have st : Real.sqrt (V3_D.sq ((2:ℝ) • w)) ≤ 1 := by
    rw [sq_smul,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    linarith
  have hU := u S D hs pr t m h₁ hd hm hl _ st
  refine ⟨fun j hj => ?_⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have z₀ := z S D hs pr t m hM hd hl
  have u₀ : Net.Tilt S.P (tor Φp S) m w A' C₃ U := ⟨sr,ms,a1,low,hU⟩
  have tr := Net.trace hd hm hj u₀ hC (fun r q => (z₀ r q).1) o
  have cb := Net.checker hd hm hj u₀ hC (fun r q => (z₀ r q).2) o
  rw [← hs.same.σ]
  refine ⟨tr,cb.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have n := Net.norm_nn
  have p' := Net.cash hC U
  have v' : 0 < 2 + Net.geom S.P.σ := by linarith [Net.geom_one sr.σ]
  refine mul_le_mul ?_ (le_base sr a j) (Rows.share_nn sr a j) (by positivity)
  apply mul_le_mul_of_nonneg_right _ n
  rw [mul_right_comm 1872]
  exact mul_le_mul_of_nonneg_right (by linarith [Net.geom_one sr.σ]) p'

theorem d9_by_packed (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : BoxLaw A G14 P₀ c (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_tiles hk pf ho hμ hA hsup pu (tiles_of_packed pf ho pu hz)

end FH.DT
#print axioms FH.DT.tiles_of_packed
#print axioms FH.DT.d9_by_packed


