import FH.G22_Answers
import FH.G22_Alphabet
import FH.G22_Trim
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem Sharp.estimate (h : Sharp rk Y cs ws es n U Z q B) (hq : QOk q cq Cq)
    {b : Vec → Vec} (u : Continuous b) (p : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ v in (U : Filter Trial), G22.dues Y cs ws v +
      evalAt cs ws b j v ≤ B + (∫ x in FHE.Q, q (b x)) + (4+6*Z)*ε := by
  obtain ⟨E,e⟩ := alphabet hq u p
  obtain ⟨K,d,e₀⟩ := bound u
  have s : Tendsto (fun j : ℕ => 3*K*Z*(1/Real.sqrt (2^j))) atTop (𝓝 0) := by
    simp only [one_div]
    have x := ((Real.continuous_sqrt.tendsto 0).comp invpow).const_mul (3*K*Z)
    simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_inv,mul_zero] using x
  filter_upwards [e,h.answers E p,s.eventually_le_const p] with j k f t
  obtain ⟨a,m,y,r⟩ := k
  filter_upwards [f,h.budget j] with v g z
  have w := (abs_le.mp (z.trim (a:=b ∘ corner j) d.le
    (fun i hi => e₀ _ (corner_mem hi)))).2.trans t
  have l := (abs_le.mp (z.close p.le m y)).2
  unfold evalAt test
  linarith only [w,l,r,g a m]

#print axioms Sharp.estimate
end FH.G22
