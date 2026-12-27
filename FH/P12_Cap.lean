/- Outward orientation of a cap. A nonzero registered cap really crosses the plane used by the tile. -/
import FH.P12_Only
import FH.B_Graph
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

abbrev tail (G : Graph) (e : Fin G.E) := G.node (G.edge e).tl
abbrev head (G : Graph) (e : Fin G.E) := G.node (G.edge e).hd

open Classical in
def score (V : Box) (T : Tile) (a : Action) :=
  if a.f = T.f ∧ a.foot ∈ T.region V then -a.u.dn else 0

open Classical in
def cap (rk : RankRule) (V : Box) (T : Tile) (G : Graph) (e : Fin G.E) :=
  if Crossing V G e then score V T (capOf rk V G e) else 0

open Classical in
def registered (W : Panel) (V : Box) (T : Tile) (v u : Node) (t : ℝ) (z : ℤ) :=
  if faceOut V v = T.f ∧ hit W V (st u.site t) then z else 0

open Classical in
theorem score_eq (hw : Fits W V T) (x : Unit1) (t : ℝ) (k : Kind) (f : Face) :
    score V T ⟨t,x,f,faceFoot f x.x t,k⟩ =
    if f = T.f then if hit W V (st x.x t) then -x.dn else 0 else 0 := by
  classical
  by_cases he : f = T.f
  · subst f;simp [score,hw.foot]
  · simp [score,he]

open Classical in
theorem cap_eq (hw : Fits W V T) (hg : GraphOk Q G) (rk : RankRule) (e : Fin G.E) :
    cap rk V T G e =
    if Crossing V G e then
      if (head G e).In V then
        registered W V T (tail G e) (head G e) (capOf rk V G e).t (-(G.edge e).ne)
      else registered W V T (head G e) (tail G e) (capOf rk V G e).t (G.edge e).ne
    else 0 := by
  have h₁ (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
      (capLetters V.ph.rev z (G.edge e).pe).2.n -
        (capLetters V.ph.rev z (G.edge e).pe).1.n = z :=
    (FH.B.capLetters_spec _ _ _ hz).1
  have h₂ := hg.lab e
  have h₃ := h₁ _ h₂
  have h₄ := h₁ (-(G.edge e).ne) (by omega)
  unfold cap
  by_cases hc : Crossing V G e
  · rw [if_pos hc,if_pos hc,capOf]
    dsimp only
    rw [score_eq hw]
    by_cases he : (head G e).In V <;>
      simp only [head,tail] at he ⊢ <;> simp [he,registered,Unit1.dn,h₃,h₄,ite_and]
  · simp [hc]

#print axioms cap_eq
end FH.QG.SH.MF.Tr.R12
