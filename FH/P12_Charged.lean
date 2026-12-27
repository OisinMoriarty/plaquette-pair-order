/- A history-measurable bound for conditional translation costs. -/
import FH.P12_Shift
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

def Charged (μ : Mean) (κ u : ℝ) (F : FreeList → V3 → ℝ≥0∞) (C : ℝ) :=
  0 ≤ C ∧ ∃ g, FM g ∧ μ.E g ≤ er C ∧ ∀ fl, μ.live fl → Env κ u (F fl) (g fl)

namespace Charged

theorem from_paid {f : FreeList → ℝ} (h : Paid μ f C)
    (hu : ∀ fl, μ.live fl → Env κ u₀ (F₀ fl) (er (f fl))) :
    Charged μ κ u₀ F₀ C := by
  obtain ⟨g,m,hg,hf⟩ := h.bound
  exact ⟨h.nn,g,m,hf,fun fl hl => (hu fl hl).cost (hg fl hl)⟩

theorem zero (μ : Mean) (κ u : ℝ) : Charged μ κ u (fun _ _ => 0) 0 :=
  from_paid (Paid.const μ le_rfl) (fun _ _ => by simpa using Env.zero κ u)

theorem add (h : Charged μ κ u₀ F₀ A) (k : Charged μ κ u₀ G₀ B) :
    Charged μ κ u₀ (fun fl v => F₀ fl v + G₀ fl v) (A+B) := by
  obtain ⟨ha,f,m,hf,a⟩ := h
  obtain ⟨hb,g,n,hg,b⟩ := k
  refine ⟨add_nonneg ha hb,fun fl => f fl + g fl,fun _ i => (m _ i).add (n _ i),?_,
    fun fl hl => (a fl hl).add (b fl hl)⟩
  rw [μ.add m,ENNReal.ofReal_add ha hb]
  exact add_le_add hf hg

theorem sum (I : Finset ι) {f : ι → FreeList → V3 → ℝ≥0∞} {c : ι → ℝ}
    (h : ∀ i ∈ I, Charged μ κ u₀ (f i) (c i)) :
    Charged μ κ u₀ (fun fl v => ∑ i ∈ I, f i fl v) (∑ i ∈ I, c i) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero μ κ u₀
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem cost (h : Charged μ κ u₀ F₀ A) (hab : A ≤ B) :
    Charged μ κ u₀ F₀ B := by
  obtain ⟨ha,f,m,hf,a⟩ := h
  exact ⟨ha.trans hab,f,m,hf.trans (ENNReal.ofReal_le_ofReal hab),a⟩

end Charged
#print axioms Charged.sum
end FH.QG.SH.MF.Tr.R12
