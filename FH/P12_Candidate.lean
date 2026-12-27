/- Pointwise comparison of the actual F.11′ flux with the real-time physical current on a fitted panel. -/
import FH.P12_Split
import FH.P12_Face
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

def Clear (V : Box) (G : Graph) (fl : FreeList) :=
  (∀ i, live V (G.node i)) ∧ ∀ i, fl.2.1 i ≠ V.t0

theorem candidate (hw : Fits W V T) (hv : Wide V) (hp : Protected w.Q V)
    (hl : μ.live fl) (hc : Clear V w.G fl) (h : Honest μ (watch c w))
    (hd : 4 ≤ D) (hh : D+4 ≤ L) (hr : CapReach rk V w.G D) :
    |FH.Fc rk c.P (w.h fl) V T - sgn T.f *
      face (watch c w) W.dir (W.start V) (W.stop V) W.along W.tall fl (W.index V)| ≤
        edgeCharge (watch c w) W.dir L W.along W.tall fl (W.index V) := by
  obtain ⟨g,hg⟩ := split_flux hw hv (w.h fl) hc.2 (h.moves fl hl) c.P rk
  rw [hg,show (w.h fl).fl = fl from rfl,registered_physical hw.duration,mul_add _ (_ + _) _,add_sub_add_left_eq_sub]
  exact graph_error hw h.graph hv hp hc.1 hd hh hr g fl

def cost (H : Observer) (o : Fin 3) (L a b : ℕ) :=
  Layer.fringePlus H o a b + edgeCharge H o L a b

theorem candidate_abs (hw : Fits W V T) (hv : Wide V) (hp : Protected w.Q V)
    (hl : μ.live fl) (hc : Clear V w.G fl) (h : Honest μ (watch c w))
    (hd : 4 ≤ D) (hh : D+4 ≤ L) (hr : CapReach rk V w.G D)
    (hi : Margin w.Q S W.dir n W.along W.tall) (hn : 0 < n) (ha : W.index V ∈ S)
    (hs : W.Sized r) :
    |(|FH.Fc rk c.P (w.h fl) V T| -
      |plate W.along W.tall (field (watch c w) W.dir).nx fl (W.index V)|)| ≤
        cost (watch c w) W.dir L W.along W.tall fl (W.index V) := by
  have h₁ := (abs_abs_sub_abs_le _ _).trans (candidate hw hv hp hl hc h hd hh hr)
  rw [abs_mul,sgn,abs_neg,abs_inw,one_mul] at h₁
  obtain ⟨u₀,u₁,v₀,v₁⟩ := Avg.Patch.residual hs V
  have h₂ := (abs_abs_sub_abs_le _ _).trans (Layer.real_face h hl hi hn ha u₀ u₁ v₀ v₁)
  rw [cost,Pi.add_apply,Pi.add_apply,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

#print axioms candidate_abs
end FH.QG.SH.MF.Tr.R12
