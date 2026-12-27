import FH.G22_Budget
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

def uv (U : Ultrafilter ι) (f : ι → ℝ) := limUnder (U : Filter ι) f

theorem uv_t {V : Ultrafilter ι} {m : ι → ℝ}
    (h : ∀ᶠ i in (V : Filter ι), |m i| ≤ K) :
    Tendsto m V (𝓝 (uv V m)) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a:=-K) (b:=K)).ultrafilter_le_nhds (V.map m) (by
    rw [le_principal_iff]; show m ⁻¹' _ ∈ (V : Filter ι)
    exact h.mono (fun _ p => abs_le.mp p))
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem uv_le {V : Ultrafilter ι} {m : ι → ℝ}
    (h : ∀ᶠ i in (V : Filter ι), |m i| ≤ K) :
    |uv V m| ≤ K := le_of_tendsto (uv_t h).abs h

def scales := Ultrafilter.of (atTop : Filter ℕ)

theorem toward : (scales : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

#print axioms uv_t
end FH.G22
