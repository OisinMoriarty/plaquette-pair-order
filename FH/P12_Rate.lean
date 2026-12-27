/- A bound for every admissible panel at a fixed phase, involving the same law and constants as F.12v. -/
import FH.P12_Ready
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

namespace Ready
variable (h : Ready Y₀ n rk₀ c w ξ κ₀ β γ α B C M ε)
include h

theorem cell (ho : Room w.Q V (ξ*c.D)) (hv : Wide V) (hd : c.D ≤ ratioK Y₀ * V.s)
    (hw : Fits W V T) (hs : Uses R W r) (ht : Avg.DepthOK ξ c.D r R.m)
    (hl : h.law.sample.mean.live fl) (hc : Clear V w.G fl) (hr : 0 < r) :
    W.index V ∈ anchors w.Q W.dir (2^R.m) R.a R.b ∧
      er (expense (FH.W.rkF rk₀) c.P r T (w.h fl) V) ≤
      er (r^3 * R12.grant (watch c w) W.dir (radius Y₀ M) R fl (W.index V)) := by
  have ha : W.index V ∈ anchors w.Q W.dir (2^R.m) R.a R.b := by
    rw [hs.a,hs.b]
    exact belongs hw ho ht.room (pow_pos (by decide) _)
  have hp := protect ho (by linarith [h.room_lower])
  have hh : 4 ≤ 5+M*ratioK Y₀^3 := by
    linarith [mul_pos h.pos (pow_pos (ratioK_pos h.fixed) 3)]
  refine ⟨ha,ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact cover hw hv hp hl hc h.law.honest hh (Nat.le_ceil _) (h.perturb hp hd)
    (safe _ _ _ _ _) (pow_pos (by decide) _) ha hs hr

theorem tile (hu : w.A c γ ≤ A) (hx : c.H = ⊤ ∨ c.D^(-Y₀.κd/2)*c.T ≤ A)
    (ho : ρ.Ok c.P c.D ξ κ₀ w.Q) (hj : j ≤ lastLevel c.P.B ρ.u)
    (hf : ρ.law ph ≠ 0) (hT : T ∈ tilesAt j) :
    Charged h.law.sample.mean ρ.κ ρ.u
      (fun fl v => er (expense (FH.W.rkF rk₀) c.P (ρ.u/2^j) T (w.h fl) (cand ph ρ.x ρ.u v)))
      (listPrice c.D c.P.σ A (ρ.u/2^j) (spread (ratioK Y₀) κ₀) (quoted Y₀ ξ α B C M ε)) := by
  let r := ρ.u/2^j
  obtain ⟨hd,hr,hr'⟩ := R12.level h.fixed h.law.same h.enough ho hj
  have hl : r ≤ c.D := hr'.trans ho.2.1
  have hr₁ : 1 ≤ r := le_trans (by norm_num) hr
  have hr₀ := zero_lt_one.trans_le hr₁
  obtain ⟨W,hw,hW,_,hb,h₁,h₂,_⟩ := patch_embedding ph ρ.x ρ.u j T hr hT
  obtain ⟨m,hm⟩ := Avg.choose_depth h.inner h.room hr₁ hl
  let R : Patch := ⟨W.along,W.tall,2*r,m,h₁,h₂,hm.low⟩
  have hs : Uses R W r := ⟨rfl,rfl,rfl,hW,hb⟩
  refine registered_cost (ratioK_pos h.fixed) h.shift ho.2.2.2.1 h.dpos hd W ρ.x ph
    (R12.grant (watch c w) W.dir (radius Y₀ M) R) (grant_nn _ _ _ _) hr₀.le
    (h.grant hu hx hr₁ hl hs hm) ?_
  intro fl hf'
  have hp : 256 ≤ ρ.u := hr.trans hr'
  filter_upwards [clear_ae w.G fl ph ρ.x ρ.u (by linarith)] with v hc hv
  exact h.cell (ho.2.2.2.2.2 ph v hf hv) (wide hp ph ρ.x v) hd (hw v) hs hm hf' hc hr₀

end Ready
#print axioms Ready.tile
end FH.QG.SH.MF.Tr.R12
