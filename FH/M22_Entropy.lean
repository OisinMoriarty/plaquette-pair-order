/- A union over exp(O(D)) choices still has vanishing cost, uniformly in the index. -/
import FH.M22_Limit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}

theorem room (D T k : ℝ) (hd : 0 ≤ D) (h : D^2 ≤ T) (g : k+1 ≤ D) :
    Real.exp (k*D)*Real.exp (-T) ≤ Real.exp (-D) := by
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right g hd]

theorem reliable {P : Trial → Prop} (h : Selected rk cs ws es n U)
    (a : Accounts rk cs ws Z) (K : ℝ)
    (g : ∀ᶠ m in atTop, ∀ b : Bank rk (cs m) (ws m) Z,
      Risk b.sample.mean (fun fl => P (m,fl))
      (Real.exp (K*(cs m).D)*Real.exp (-(cs m).T))) :
    ∀ᶠ v in (U : Filter Trial), P v := by
  apply h.accept
  intro ε p
  filter_upwards [g,a.stable,a.energy,a.top.eventually_ge_atTop (K+1),
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp a.top).eventually_le_const p]
    with m k b d y z _
  exact (k b).mono (fun _ _ => id)
    ((room _ _ _ (by linarith [b.large]) d y).trans z)

#print axioms reliable
end FH.M22
