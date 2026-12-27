/- Unlike the elementary rank interface, the B rank still counts crossing edges above Ms.
   This yields a uniform perturbation bound, whether or not the candidate passes its tests. -/
import FH.P12_Edges
import FH.W_WF
import FH.W_Rank
import FH.BP_Slots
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

variable {rk₀ : FH.B.RankRule} {J : ℝ}

theorem full_count (hm : Paid μ (massBound H) M) : (nFull H.Q H.G:ℝ) ≤ M := by
  have hc : Paid μ (fun _ => (nFull H.Q H.G:ℝ)) M :=
    hm.shrink fun fl _ => by
      unfold massBound
      linarith [Nat.cast_nonneg (α:=ℝ) fl.1,Nat.cast_nonneg (α:=ℝ) (nFull H.Q H.G)]
  have hh := hc.le
  rw [μ.const] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hm.nn).mp hh

theorem rank_bound (h : FH.B.RankOk n rk₀) (hg : GraphOk Q G) (hp : Protected Q V)
    (he : Crossing V G e) : FH.W.rkF rk₀ V G e ≤ nFull Q G := by
  classical
  have q := ((h.bij V (FH.W.toB G)).1 (Finset.mem_coe.mpr ((FH.W.cross_iff V G e).mpr he))).2
  rw [FH.W.cross_card] at q
  exact q.trans (Finset.card_le_card fun _ h' => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hp.cross hg (Finset.mem_filter.mp h').2⟩)

theorem slot_bound (hm : 0 ≤ M) (hj : 0 ≤ J) (hd : 0 ≤ D) (hs : D ≤ J*V.s)
    (hr : (a:ℝ) ≤ M*D^3) (j : ℤ) :
    |capTime V j a - j| ≤ M*J^3 := by
  have hu : (a:ℝ) ≤ M*J^3*(Ms V.s:ℝ) := by
    refine hr.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hs 3) hm).trans ?_)
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (FH.BP.ms_lower _) (by positivity)
  have hη : η = (1:ℝ)/200 := rfl
  have hp : 0 ≤ η*a/(2*((Ms V.s:ℝ)+1)) := by rw [hη]; positivity
  unfold capTime
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hp,
    show |if V.ph.rev then (-1:ℝ) else 1| = 1 by split <;> norm_num,one_mul,hη]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hu,show (0:ℝ) ≤ M*J^3 by positivity,Nat.cast_nonneg (α:=ℝ) a]

theorem reach (h : FH.B.RankOk n rk₀) (hg : GraphOk Q G) (hc : CapBase G)
    (hp : Protected Q V) (hm : 0 ≤ M) (hj : 0 ≤ J) (hd : 0 ≤ D) (hs : D ≤ J*V.s)
    (hr : (nFull Q G:ℝ) ≤ M*D^3) : CapReach (FH.W.rkF rk₀) V G (5+M*J^3) := by
  classical
  intro e he
  let i := if (head G e).In V then (G.edge e).hd else (G.edge e).tl
  have hn : |(G.node i).time - (tail G e).time| ≤ 4 := by
    unfold i
    split
    · exact (edges_short hg e).t
    · simp [tail]
  have st := slot_bound hm hj hd hs ((Nat.cast_le.mpr (rank_bound h hg hp he)).trans hr)
    (baseOf V (G.node i))
  have hn' := FH.W.base_near V (hc i)
  have eq : (capOf (FH.W.rkF rk₀) V G e).t =
      capTime V (baseOf V (G.node i)) (FH.W.rkF rk₀ V G e) := by
    simp only [capOf,i,head,apply_ite (G.node)]
  rw [eq]
  simp only [abs_le] at st hn hn' ⊢
  constructor <;> linarith only [st,hn,hn']

#print axioms reach
#print axioms full_count
end FH.QG.SH.MF.Tr.R12
