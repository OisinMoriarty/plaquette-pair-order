/- Uniformity includes rectangles chosen after the history from an exponential-size catalogue. -/
import FH.M22_Fixed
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
variable {τ : Type} {P : τ → FreeList → Prop} {T₀ : Finset τ}

theorem bind (h : ∀ u ∈ T₀, Risk μ (P u) ε) (he : 0 ≤ ε)
    (p : (T₀.card:ℝ) ≤ Real.exp (K*c.D)) :
    Risk μ (fun fl => ∀ u ∈ T₀, P u fl) (Real.exp (K*c.D)*ε) :=
  (M22.union h).mono (fun _ _ => id) (mul_le_mul_of_nonneg_right p he)

theorem uniform (h : Selected rk cs ws es n U) (a : Accounts rk cs ws Z)
    (T₀ : ℕ → Finset τ) (I : ℕ → τ → Finset ι) (f : ℕ → τ → ι → Box)
    (p : ∀ᶠ m in atTop, ((T₀ m).card:ℝ) ≤ Real.exp (K*(cs m).D))
    (e : 0 < t) (L : ℝ) (o : Fin 3) :
    ∀ᶠ v in (U : Filter Trial), ∀ i ∈ T₀ v.1, ((I v.1 i).card:ℝ) ≤ L →
      Group (cs v.1) t (I v.1 i) (f v.1 i) →
      amount (watch (cs v.1) (ws v.1)) o (I v.1 i) (f v.1 i) v.2 ≤
        Z*(1/t)*stock (cs v.1) := by
  refine reliable h a K ?_
  filter_upwards [p,fixed a e L] with m d g b
  refine bind (T₀:=T₀ m) ?_ (Real.exp_pos _).le d
  intro i hi
  by_cases z : ((I m i).card:ℝ) ≤ L ∧ Group (cs m) t (I m i) (f m i)
  · exact (b.give _ _ _ _ _ _ _ (g _ _ _ z.1 z.2) o).mono
      (fun _ _ w _ _ => w) le_rfl
  · exact risk_zero _ _ (fun _ _ k q => (z ⟨k,q⟩).elim) (Real.exp_pos _).le

#print axioms uniform
end FH.M22
