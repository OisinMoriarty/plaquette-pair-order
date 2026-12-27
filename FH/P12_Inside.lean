/- Classification of node positions at a candidate face. Open time endpoints are handled explicitly. -/
import FH.P12_Geo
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

def interior (V : Box) (f : Face) (u : Node) := 0 < dist V f (FH.pt u)

theorem site_mem (V : Box) (x : Site) :
    x ∈ V.sites ↔ (V.x1 ≤ x.1 ∧ x.1 < V.x1+V.L1) ∧
      (V.x2 ≤ x.2 ∧ x.2 < V.x2+V.L2) := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]

theorem lo (x n : ℤ) : (0:ℝ) < 1 * ((x:ℝ)-(n-1/2)) ↔ n ≤ x := by
  constructor
  · intro h
    have h₁ : n < x+1 := by exact_mod_cast (show (n:ℝ)<x+1 by linarith)
    omega
  · intro h
    have h₁ : (n:ℝ) ≤ x := by exact_mod_cast h
    linarith

theorem hi (x n : ℤ) (a : ℕ) :
    (0:ℝ) < -1 * ((x:ℝ)-(n+a-1/2)) ↔ x < n+a := by
  constructor
  · intro h
    exact_mod_cast (show (x:ℝ)<n+a by linarith)
  · intro h
    have h₁ : (x:ℝ)+1 ≤ n+a := by exact_mod_cast (show x+1 ≤ n+a by omega)
    linarith

theorem member (h : u.In V) (f : Face) : interior V f u := by
  have hs := (site_mem _ _).mp h.1
  cases f <;> simp only [interior,dist,inw,nrm,facePlane,FH.pt,lo,hi] <;>
    first | omega | linarith [h.2.1,h.2.2]

theorem outsider (h : ¬u.In V) (h₁ : faceOut V u = f) : ¬ interior V f u := by
  subst f
  simp only [Node.In,site_mem] at h
  unfold faceOut
  split_ifs <;> simp only [interior,dist,inw,nrm,facePlane,FH.pt,lo,hi]
  all_goals try first | omega | linarith
  intro ht
  exact h ⟨by omega,by linarith,by linarith⟩

structure Wide (V : Box) : Prop where
  x : 16 ≤ V.L1
  y : 16 ≤ V.L2
  t : 16 ≤ V.len

def live (V : Box) (u : Node) := u.time ≠ V.t0 ∧ u.time ≠ V.t1

theorem near_inner (h : Short u v)
    (h₁ : ¬ (interior V f u ↔ interior V f v)) :
    |nrm f (FH.pt u)-facePlane V f| ≤ 4 := by
  refine jump_near h ?_
  unfold jump side
  unfold interior at h₁
  split_ifs <;> first | decide | tauto

#print axioms member
#print axioms outsider
#print axioms near_inner
end FH.QG.SH.MF.Tr.R12
