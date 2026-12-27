/-
A sufficient pair of zero-field exponential estimates, with no event, mass, or positive-field moment parameters.
-/
import FH.DT_ObExp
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

def ZeroTiles (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C > 0, ∃ m₀ : ℕ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
    ∀ m (hm : 0 < m), m₀ ≤ m → b₀ ∣ m → (m:ℝ) ≤ (1-c.cgap)*D →
    ∀ o, O o → ∀ j ≤ lastLevel S.P.B m,
      Law0 S.P (Ψ S) m o C j (cutX m hm (trL S.P (rj m j) j)) ∧
      Law0 S.P (Ψ S) m o C j (cutX m hm (frozenL (rj m j) j))

set_option maxHeartbeats 750000 in
theorem tiles_of_zero
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : ZeroTiles A G14 P₀ c O (tor Φp)) : D9Tiles A G14 P₀ c O (tor Φp) := by
  obtain ⟨C,hC,M,z⟩ := hz
  obtain ⟨C₃,U,m₁,u⟩ := pu
  obtain ⟨R,hR⟩ := Rows.shape_uniform P₀ c
  obtain ⟨Cpx,m₀,p⟩ := pf
  refine ⟨4*|C₃|,fun C₂ => ⟨price C U,((max M (max m₁ (max R m₀)):ℕ):ℝ),?_⟩⟩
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
  obtain ⟨tr,cb⟩ := z S D hs pr t m hm hM hd hl o ok j hj
  exact ⟨transfer sr hd hm ms a1 low hU hC jm_tr tr,
    (transfer sr hd hm ms a1 low hU hC jm_frozen cb).trans
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_base sr a j) (by unfold price; positivity))) _)⟩

theorem d9_by_zero (hk : 0 < P₀.K)
    (pf : KQ.Pfx P₀ c Ok Φp)
    (ho : ∀ S D, SOk P₀ c S → Tori G14 c S D → Ok S D)
    (hμ : 0 ≤ c.cμ)
    (hA : ∀ S s, A.P S s → MarkedP rk X Cp S s)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G14 c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (pu : PerUnit A G14 P₀ c (tor Φp))
    (hz : ZeroTiles A G14 P₀ c O (tor Φp)) : D9 A G14 P₀ c O (tor Φp) :=
  d9_tiles hk pf ho hμ hA hsup pu (tiles_of_zero pf ho pu hz)

end FH.DT
#print axioms FH.DT.tiles_of_zero
#print axioms FH.DT.d9_by_zero

