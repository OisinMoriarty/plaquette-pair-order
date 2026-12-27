/- Interior depth of the face supplies room for two forward clock ticks. -/
import FH.I17_Grid
import FH.P12_Center
import FH.BP_Room
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}

theorem stationary (h : y ∈ V.sites) (a : V.t0 ≤ t) (b : t ≤ V.t1) :
    ((y.1:ℝ),(y.2:ℝ),t) ∈ V.set := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (R12.site_mem V y).mp h
  have h₁' : (V.x1:ℝ) ≤ y.1 := by exact_mod_cast h₁
  have h₂' : (y.1:ℝ)+1 ≤ V.x1+(V.L1:ℝ) := by exact_mod_cast (Int.add_one_le_of_lt h₂)
  have h₃' : (V.x2:ℝ) ≤ y.2 := by exact_mod_cast h₃
  have h₄' : (y.2:ℝ)+1 ≤ V.x2+(V.L2:ℝ) := by exact_mod_cast (Int.add_one_le_of_lt h₄)
  simp only [Box.set,Set.mem_setOf_eq]
  exact ⟨by linarith,by linarith,by linarith,by linarith,a,b⟩

theorem forward (h : Q.deep ((y.1:ℝ),y.2,t) ξ) (k : 20+2*g.ht ≤ ξ)
    (l : t < u) (r : u ≤ t+2*g.ht) : Q.deep ((y.1:ℝ),y.2,u) 20 := by
  intro z hz
  simp only [Q3,Set.mem_setOf_eq,abs_le] at hz
  apply h
  simp only [Q3,Set.mem_setOf_eq,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem deep_in (h : Q.deep ((y.1:ℝ),y.2,t) 20) :
    y ∈ Q.sites ∧ Q.t0 ≤ t ∧ t < Q.t1 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := BP.deep_faces (by norm_num) h
  dsimp only at a b c d e f
  rw [R12.site_mem Q y]
  exact ⟨⟨⟨by exact_mod_cast (show (Q.x1:ℝ) ≤ y.1 by linarith),
           by exact_mod_cast (show (y.1:ℝ) < Q.x1+(Q.L1:ℝ) by linarith)⟩,
          by exact_mod_cast (show (Q.x2:ℝ) ≤ y.2 by linarith),
          by exact_mod_cast (show (y.2:ℝ) < Q.x2+(Q.L2:ℝ) by linarith)⟩,
          by linarith,by linarith⟩

#print axioms stationary
#print axioms forward
#print axioms deep_in
end Grid
end FH.I17
