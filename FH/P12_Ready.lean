/- The inputs for one stage of a witness sequence. All costs use fixed data or the chosen uniform count allowance. -/
import FH.P12_Wide
import FH.P12_Phase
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

def radius (Y : Fixd) (M : ℝ) := ⌈5+M*ratioK Y^3+4⌉₊

def quoted (Y : Fixd) (ξ α B C M ε : ℝ) :=
  facePrice (radius Y M) (Avg.reach ξ) Y.P₀.σ α B C M ε

def stageFactor (Y : Fixd) (ξ κ₀ α B C M ε : ℝ) :=
  6 * spread (ratioK Y) κ₀ * quoted Y ξ α B C M ε

structure Ready (Y : Fixd) (n : ℕ) (rk₀ : FH.B.RankRule) (c : Case) (w : Wit)
    (ξ κ₀ β γ α B C M ε : ℝ) : Prop where
  fixed : FixOk Y
  rank : FH.B.RankOk n rk₀
  cubes : w.Q.IsCube ∧ w.Q.s = c.D
  cap : CapBase w.G
  pos : 0 < M
  inner : 0 < ξ
  shift : 0 < κ₀
  strength : Strong α ε
  enough : ratioK Y * Y.P₀.B ≤ c.D
  room : 64/ξ ≤ c.D
  cheap : Thin.slabPrice (256*C) Y.P₀.σ * c.D^Y.P₀.σ ≤ ε/128 * c.D^(2*Y.κd)
  law : Season Y (FH.W.rkF rk₀) c w β γ α B C M

theorem quote_pos (hy : FixOk Y₀) (ha : 0 < α) (hb : 0 < B) (hc : 0 < C)
    (hm : 0 < M) (he : Strong α ε) (ξ : ℝ) :
    0 < quoted Y₀ ξ α B C M ε :=
  facePrice_pos ⟨(Avg.reach_pos ξ).le,hy.g11.1,ha,hb,hc,hm,he.pos⟩ _

namespace Ready
variable (h : Ready Y₀ n rk₀ c w ξ κ₀ β γ α B C M ε)
include h

theorem dpos : 0 < c.D := by linarith [h.law.large]

theorem room_lower : 64 ≤ ξ*c.D := by
  have e := (div_le_iff₀ h.inner).mp h.room
  rwa [mul_comm]

theorem perturb (hp : Protected w.Q V) (hs : c.D ≤ ratioK Y₀ * V.s) :
    CapReach (FH.W.rkF rk₀) V w.G (5+M*ratioK Y₀^3) :=
  reach h.rank h.law.honest.graph h.cap hp h.pos.le (ratioK_pos h.fixed).le
    h.dpos.le hs (full_count h.law.money)

theorem grant (hu : w.A c γ ≤ A) (hx : c.H = ⊤ ∨ c.D^(-Y₀.κd/2)*c.T ≤ A)
    (hr : 1 ≤ r) (hl : r ≤ c.D) (hs : Uses R W r) (ht : Avg.DepthOK ξ c.D r R.m) :
    Paid h.law.sample.mean
      (fun fl => ∑ p ∈ anchors w.Q W.dir (2^R.m) R.a R.b,
        R12.grant (watch c w) W.dir (radius Y₀ M) R fl p)
      (quoted Y₀ ξ α B C M ε * allot c.D c.P.σ A r) := by
  have h₁ := grant_allot h.law h.fixed h.strength h.pos h.cheap hu hx hr hl hs ht h.cubes
    (radius Y₀ M)
  unfold quoted
  have he := h.law.same.2.2.1
  rwa [←he]

end Ready
#print axioms Ready.perturb
#print axioms Ready.grant
end FH.QG.SH.MF.Tr.R12
