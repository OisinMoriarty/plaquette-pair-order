/- All mesoscopic variations hold along the selected histories simultaneously. -/
import FH.M22_Mesh
import FH.M22_Uniform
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
variable {τ : Type}

theorem depths (h : Selected rk cs ws es n U) (a : Accounts rk cs ws Z)
    (T₀ : ℕ → Finset τ) (N : ℕ → τ → ℝ)
    (I : ℕ → τ → Finset ι) (f : ℕ → τ → ι → Box)
    (p : ∀ᶠ m in atTop, ((T₀ m).card:ℝ) ≤ Real.exp (K*(cs m).D))
    (o : Fin 3) :
    ∀ᶠ v in (U : Filter Trial), ∀ i ∈ T₀ v.1,
      Mesh (cs v.1) (N v.1 i) (I v.1 i) (f v.1 i) →
      amount (watch (cs v.1) (ws v.1)) o (I v.1 i) (f v.1 i) v.2 ≤
        Z*Real.sqrt (N v.1 i)*stock (cs v.1) := by
  refine reliable h a K ?_
  filter_upwards [p,a.energy,a.surface 1 one_pos] with m d g y b
  rw [one_mul] at y
  refine bind (T₀:=T₀ m) ?_ (Real.exp_pos _).le d
  intro i hi
  by_cases z : Mesh (cs m) (N m i) (I m i) (f m i)
  · have e : N m i / Real.sqrt (N m i) = Real.sqrt (N m i) :=
      (div_eq_iff (Real.sqrt_pos.mpr (zero_lt_one.trans_le z.depth)).ne').mpr
        (Real.mul_self_sqrt (zero_le_one.trans z.depth)).symm
    have r := b.give _ _ _ _ _ _ _ (z.frame g y) o
    rw [e] at r
    exact r.mono (fun _ _ w _ => w) le_rfl
  · exact risk_zero _ _ (fun _ _ k => (z k).elim) (Real.exp_pos _).le

#print axioms depths
end FH.M22
