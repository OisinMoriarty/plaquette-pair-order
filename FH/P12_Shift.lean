/- A measurable majorant may be chosen separately for each fixed history and phase.
   This allows finite sums even for lower integrals of arbitrary rank-dependent tests. -/
import FH.P12_Cell
import FH.FR_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}
variable {c : Case} {w : Wit} {R : Patch} {Y₀ : Fixd} {rk₀ : FH.B.RankRule}
variable {J K ε σ ξ : ℝ}
open Gauge
variable {ph : Phase} {X₀ v₀ : V3} {d₀ u₀ κ κ₀ ξ₀ : ℝ} {ρ : RCand} {j : ℕ}
open Classical
variable {ι : Type} {f₀ g₀ : V3 → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
variable {F₀ G₀ : FreeList → V3 → ℝ≥0∞}

def Env (κ u : ℝ) (f : V3 → ℝ≥0∞) (C : ℝ≥0∞) :=
  ∃ g, Measurable g ∧ placeE κ u g ≤ C ∧
    ∀ᵐ v : V3 ∂volume.restrict (cubeS κ u), f v ≤ g v

namespace Env

theorem le (h : Env κ u₀ f₀ c₁) : placeE κ u₀ f₀ ≤ c₁ := by
  obtain ⟨g,_,hg,hf⟩ := h
  exact (mul_le_mul_left' (lintegral_mono_ae hf) _).trans hg

theorem cost (h : Env κ u₀ f₀ c₁) (hc : c₁ ≤ c₂) : Env κ u₀ f₀ c₂ := by
  obtain ⟨g,m,hg,hf⟩ := h
  exact ⟨g,m,hg.trans hc,hf⟩

theorem zero (κ u : ℝ) : Env κ u (fun _ => 0) 0 :=
  ⟨fun _ => 0,measurable_const,by simp [placeE],Eventually.of_forall fun _ => le_rfl⟩

theorem add (h : Env κ u₀ f₀ c₁) (k : Env κ u₀ g₀ c₂) :
    Env κ u₀ (fun v => f₀ v + g₀ v) (c₁+c₂) := by
  obtain ⟨f,m,hf,a⟩ := h
  obtain ⟨g,n,hg,b⟩ := k
  refine ⟨fun v => f v + g v,m.add n,?_,?_⟩
  · rw [placeE_add _ _ _ m]
    exact add_le_add hf hg
  · filter_upwards [a,b] with v u w
    exact add_le_add u w

theorem sum (I : Finset ι) {f : ι → V3 → ℝ≥0∞} {c : ι → ℝ≥0∞}
    (h : ∀ i ∈ I, Env κ u₀ (f i) (c i)) :
    Env κ u₀ (fun v => ∑ i ∈ I, f i v) (∑ i ∈ I, c i) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero κ u₀
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem shrink (h : Env κ u₀ f₀ c₁)
    (he : ∀ᵐ v : V3 ∂volume.restrict (cubeS κ u₀), g₀ v ≤ f₀ v) :
    Env κ u₀ g₀ c₁ := by
  obtain ⟨f,m,hf,a⟩ := h
  refine ⟨f,m,hf,?_⟩
  filter_upwards [a,he] with v u w
  exact w.trans u

end Env
#print axioms Env.sum
end FH.QG.SH.MF.Tr.R12
