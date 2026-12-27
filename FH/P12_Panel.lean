/- One allowance suffices for all real shifts with a given lattice anchor. -/
import FH.P12_Candidate
import FH.P12_Season
import FH.SH_UCover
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

structure Uses (R : Patch) (W : Panel) (r : ℝ) : Prop where
  a : R.a = W.along
  b : R.b = W.tall
  scale : R.r = 2*r
  sized : W.Sized r
  nonempty : 0 < R.b

def grant (H : Observer) (o : Fin 3) (L : ℕ) (R : Patch) :=
  R.cover (field H o) (cost H o L R.a R.b)

theorem grant_nn (H : Observer) (o : Fin 3) (L : ℕ) (R : Patch) (fl : FreeList) (p : Pos) :
    0 ≤ grant H o L R fl p := by
  unfold grant Patch.cover hfun
  exact add_nonneg (mul_nonneg (by norm_num) (le_min (sq_nonneg _) (abs_nonneg _)))
    (by positivity)

theorem cover (hw : Fits W V T) (hv : Wide V) (hp : Protected w.Q V)
    (hl : μ.live fl) (hc : Clear V w.G fl) (h : Honest μ (watch c w))
    (hd : 4 ≤ D) (hh : D+4 ≤ L) (hr : CapReach rk V w.G D)
    (hi : Margin w.Q S W.dir n R.a R.b) (hn : 0 < n) (ha : W.index V ∈ S)
    (hs : Uses R W r) (ht : 0 < r) :
    hfun (|FH.Fc rk c.P (w.h fl) V T|/r^2) ≤ grant (watch c w) W.dir L R fl (W.index V) := by
  rw [hs.a,hs.b] at hi
  have hh' := compare_flux ht (candidate_abs hw hv hp hl hc h hd hh hr hi hn ha hs.sized)
  rw [abs_abs] at hh'
  rw [grant,Patch.cover,Patch.normFlux,Patch.raw,hs.a,hs.b,hs.scale]
  exact hh'

def sidePrice (L : ℕ) (α B M : ℝ) := 3*pinPrice α B + (12+4*fee L)*M

def facePrice (L : ℕ) (K σ α B C M ε : ℝ) :=
  32*lattice K σ α B C M ε + 32*sidePrice L α B M

theorem facePrice_pos (h : Coefficients K σ α B C M ε) (L : ℕ) :
    0 < facePrice L K σ α B C M ε := by
  have ht := h.pos
  have hf := fee_pos L
  have hp := zero_lt_one.trans_le (pinPrice_one h.quad h.side)
  have hm := h.count
  unfold facePrice sidePrice
  positivity

#print axioms cover
#print axioms facePrice_pos
end FH.QG.SH.MF.Tr.R12
