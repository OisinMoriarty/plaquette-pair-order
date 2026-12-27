/-
Every tile on a fitted box is a rectangle in the original face planes. This also holds on the two temporal faces.
-/
import FH.C8_Inner
import FH.QF_Xb
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}


def west (W : Box) (T : Tile) := pl1 W T.f T.j T.k1
def east (W : Box) (T : Tile) := pl1 W T.f T.j (T.k1+1)
def south (W : Box) (T : Tile) := pl2 W T.f T.j T.k2
def north (W : Box) (T : Tile) := pl2 W T.f T.j (T.k2+1)
def dx (W : Box) (T : Tile) := east W T - west W T
def dy (W : Box) (T : Tile) := north W T - south W T

structure Clip (Q W : Box) (T : Tile) (J : ℕ) : Prop where
  w : pl1 Q T.f J 0 ≤ west W T
  x : west W T ≤ east W T
  e : east W T ≤ pl1 Q T.f J (2^J)
  s : pl2 Q T.f J 0 ≤ south W T
  y : south W T ≤ north W T
  n : north W T ≤ pl2 Q T.f J (2^J)

structure Shape (W : Box) (κ : ℝ) (T : Tile) : Prop where
  x : |dx W T - T.width W| ≤ 256 + κ
  y : |dy W T - T.width W| ≤ 256 + κ

theorem shape {κ r : ℝ} (h : NQ W κ j r) (hm : T ∈ tilesAt T.j) :
    Shape W κ T := by
  obtain ⟨-,ha,hb⟩ := mem_tilesAt_D.mp hm
  have b := reg_w h.lat h.L1 h.L2 h.len T.f T.j ha hb
  exact ⟨b.1,b.2⟩

namespace Fit
variable (g : Fit c Q V k)
local notation "Wo" => (cell Q V k u)
include g
theorem shell_sub (hu : u ∈ skin (2^k)) :
    (Wo).sites ⊆ Q.sites ∧ Q.t0 ≤ (Wo).t0 ∧ (Wo).t1 ≤ Q.t1 := by
  obtain ⟨i,rfl⟩ := ix_onto hu
  exact g.layout.D.sub (some i) (mem_univ _)

theorem clipping (hs : u ∈ skin (2^k)) (f : Face) :
    (pl1 Q f 0 0 ≤ pl1 Wo f 0 0 ∧ pl1 Wo f 0 1 ≤ pl1 Q f 0 1) ∧
    (pl2 Q f 0 0 ≤ pl2 Wo f 0 0 ∧ pl2 Wo f 0 1 ≤ pl2 Q f 0 1) := by
  have hu := (mem_skin.mp hs).1
  obtain ⟨hx,hy,-⟩ := c0 Q V k u
  obtain ⟨ex,ey,-⟩ := g.ends hu
  have hx0 : Q.x1 ≤ (Wo).x1 := by rw [hx,← g.X0]; exact g.x_le (Nat.zero_le _) (hu 0).le
  have hy0 : Q.x2 ≤ (Wo).x2 := by rw [hy,← g.Y0]; exact g.y_le (Nat.zero_le _) (hu 1).le
  have hx1 : (Wo).x1+(Wo).L1 ≤ Q.x1+Q.L1 := by rw [ex,← g.XN];exact g.x_le (hu 0) le_rfl
  have hy1 : (Wo).x2+(Wo).L2 ≤ Q.x2+Q.L2 := by rw [ey,← g.YN];exact g.y_le (hu 1) le_rfl
  have t := (g.shell_sub hs).2
  unfold Box.t1 at t
  cases f <;> simp [pl1,pl2,xplane,tplane,hx0,hy0,hx1,hy1,t] <;> (try constructor) <;> first | exact_mod_cast hx1 | exact_mod_cast hy1

theorem clip (hu : u ∈ skin (2^k)) (h : (Wo).OnLattice) (hm : T ∈ tilesAt T.j) (J : ℕ) :
    Clip Q Wo T J := by
  obtain ⟨_,ha,hb⟩ := mem_tilesAt_D.mp hm
  obtain ⟨⟨a,b⟩,c,d⟩ := g.clipping hu T.f
  obtain ⟨⟨e1,e2⟩,e3,e4⟩ := QF.ends Q T.f J
  exact ⟨e1.trans_le (a.trans (plb h T.f T.j T.k1 ha.le).1.1),
    (pls h T.f T.j T.k1).1,((plb h T.f T.j (T.k1+1) ha).1.2.trans b).trans_eq e2.symm,
    e3.trans_le (c.trans (plb h T.f T.j T.k2 hb.le).2.1),
    (pls h T.f T.j T.k2).2,((plb h T.f T.j (T.k2+1) hb).2.2.trans d).trans_eq e4.symm⟩
end Fit
end FH.C8
#print axioms FH.C8.Fit.clip
