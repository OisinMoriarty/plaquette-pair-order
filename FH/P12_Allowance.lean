/- Put the lattice scale and endpoint charges on exactly the allowance used in (F19). -/
import FH.P12_Include
import FH.P12_SideCost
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

def allot (D σ A r : ℝ) := A + D^3*r^(σ-1)

theorem allot_le (hd : 0 ≤ D) (hr : 0 ≤ r) (σ A : ℝ) :
    A ≤ allot D σ A r := by
  unfold allot
  exact le_add_of_nonneg_right (by positivity)

theorem dyadic_le (hd : 0 ≤ D) (hr : 0 < r) (ha : 0 ≤ A) (hs : σ ≤ 1) :
    D^3*(2*r)^(σ-1) ≤ allot D σ A r :=
  (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr (by linarith : r ≤ 2*r) (sub_nonpos.mpr hs))
    (by positivity : 0 ≤ D^3)).trans (le_add_of_nonneg_left ha)

theorem volume_le (hd : 0 ≤ D) (hr : 1 ≤ r) (ha : 0 ≤ A) (hs : 0 ≤ σ) :
    D^3 ≤ 2*r * allot D σ A r := by
  have hp := zero_lt_one.trans_le hr
  have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hr hs) (show 0 ≤ D^3 by positivity)
  have h₂ : r * (D^3*r^(σ-1)) = D^3 * r^σ := by
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  unfold allot
  linarith [mul_nonneg hp.le ha,show 0 ≤ D^3 by positivity]

theorem grant_allot (h : Season Y₀ rk c w β γ α B C M) (hy : FixOk Y₀)
    (he : Strong α ε) (hm : 0 < M)
    (hp : Thin.slabPrice (256*C) Y₀.P₀.σ * c.D^Y₀.P₀.σ ≤ ε/128 * c.D^(2*Y₀.κd))
    (hu : w.A c γ ≤ A) (hx : c.H = ⊤ ∨ c.D^(-Y₀.κd/2)*c.T ≤ A)
    (hr : 1 ≤ r) (hl : r ≤ c.D) (hs : Uses R W r) (ht : Avg.DepthOK ξ c.D r R.m)
    (hq : w.Q.IsCube ∧ w.Q.s = c.D) (L : ℕ) :
    Paid h.sample.mean
      (fun fl => ∑ p ∈ anchors w.Q W.dir (2^R.m) R.a R.b, grant (watch c w) W.dir L R fl p)
      (facePrice L (Avg.reach ξ) c.P.σ α B C M ε * allot c.D c.P.σ A r) := by
  have ha := zero_le_one.trans (h.one.trans hu)
  have hd : 0 ≤ c.D := by linarith [h.large]
  have hr' := zero_lt_one.trans_le hr
  have hk := (Avg.reach_pos ξ).le
  have hA := allot_le hd hr'.le c.P.σ A
  exact grant_paid h hy he hk hm hp (by rw [hs.scale];linarith)
    (hs.scale.le.trans ht.high) hs.nonempty (anchors_card hq.1 hq.2 h.large _ _ _ _)
    (safe _ _ _ _ _) (hu.trans hA)
    (by rw [hs.scale];exact dyadic_le hd hr' ha h.upper)
    (hx.imp_right (fun h => h.trans hA))
    (by rw [hs.scale];exact volume_le hd hr ha h.sigma.le) L

#print axioms grant_allot
end FH.QG.SH.MF.Tr.R12
