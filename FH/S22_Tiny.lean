import FH.S22_Terms
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}

def tax (L M : ℝ) := dens * L^3 * (4096*M^2)

def Tiny (σ L : ℝ) (n : ℕ) (τ : ℝ) :=
  ((2:ℝ)^n)^4 * L^4 * τ^2 ≤ reserve σ

def Fine (σ L : ℝ) (n : ℕ) (M ε : ℝ) :=
  ((2:ℝ)^n)^4 * L^4 * (tax L M*ε) ≤ reserve σ

theorem tiny (s : σ < 1) (L : ℝ) (n : ℕ) : ∃ τ > 0, Tiny σ L n τ := by
  have u : Tendsto (fun t : ℝ => ((2:ℝ)^n)^4 * L^4 * t^2) (𝓝[>] 0) (𝓝 0) := by
    have v : Continuous (fun t : ℝ => ((2:ℝ)^n)^4 * L^4 * t^2) := by fun_prop
    simpa using (v.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨τ,a,b⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (u.eventually
    (gt_mem_nhds (reserve_pos s)))).exists
  exact ⟨τ,a,b.le⟩

theorem fine (s : σ < 1) (L : ℝ) (n : ℕ) (M : ℝ) :
    ∃ ε > 0, Fine σ L n M ε := by
  have u : Tendsto (fun t : ℝ => ((2:ℝ)^n)^4 * L^4 * (tax L M*t)) (𝓝[>] 0) (𝓝 0) := by
    have v : Continuous (fun t : ℝ => ((2:ℝ)^n)^4 * L^4 * (tax L M*t)) := by fun_prop
    simpa using (v.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨ε,a,b⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (u.eventually
    (gt_mem_nhds (reserve_pos s)))).exists
  exact ⟨ε,a,b.le⟩

#print axioms tiny
#print axioms fine
end FH.S22
