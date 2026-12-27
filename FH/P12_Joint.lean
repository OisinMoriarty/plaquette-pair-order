/- The claimed bound on the joint law, including the original unenlarged allowance when H = ∞. -/
import FH.P12_Rate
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

theorem f19 (hu : w.A c γ ≤ A) (hx : c.H = ⊤ ∨ c.D^(-Y₀.κd/2)*c.T ≤ A)
    (ho : ρ.Ok c.P c.D ξ κ₀ w.Q) (hj : j ≤ lastLevel c.P.B ρ.u) :
    F19 (FH.W.rkF rk₀) c w (stageFactor Y₀ ξ κ₀ α B C M ε) A ρ j := by
  let r := ρ.u/2^j
  let a := spread (ratioK Y₀) κ₀
  let b := quoted Y₀ ξ α B C M ε
  let F (h : MHist) (V : Box) := er (∑ T ∈ tilesAt j, expense (FH.W.rkF rk₀) c.P r T h V)
  refine phase_bound h.law.sample ho.2.2.1 F ?_
  intro ph hf
  have hr : 0 < r := by
    have h₁ := (R12.level h.fixed h.law.same h.enough ho hj).2.1
    unfold r;linarith
  have hl : r*2^j ≤ c.D := by rw [show r=ρ.u/2^j from rfl,div_mul_cancel₀ _ (by positivity)];exact ho.2.1
  have hq := quote_pos h.fixed h.law.quad h.law.skin h.law.area h.pos h.strength ξ
  have hA := zero_le_one.trans (h.law.one.trans hu)
  have hs : 0 ≤ a := (spread_pos (ratioK_pos h.fixed) h.shift).le
  have he (u : MHist) (V : Box) : F u V =
      ∑ T ∈ tilesAt j, er (expense (FH.W.rkF rk₀) c.P r T u V) :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => expense_nn hr _ _ _ _ _
  simp only [he]
  refine Charged.cost (Charged.sum (tilesAt j)
    (c:=fun _ => listPrice c.D c.P.σ A r a b)
    (f:=fun T fl v => er (expense (FH.W.rkF rk₀) c.P r T (w.h fl) (cand ph ρ.x ρ.u v)))
    (fun _ hT => h.tile hu hx ho hj hf hT)) ?_
  exact level_bill h.dpos hr hl hA hs hq.le _

theorem both (ho : ρ.Ok c.P c.D ξ κ₀ w.Q) (hj : j ≤ lastLevel c.P.B ρ.u) :
    let C' := stageFactor Y₀ ξ κ₀ α B C M ε
    F19 (FH.W.rkF rk₀) c w C' (Ahat Y₀ c w γ) ρ j ∧
    (c.H = ⊤ → F19 (FH.W.rkF rk₀) c w C' (w.A c γ) ρ j) := by
  have ht : 0 ≤ c.T := by have := h.dpos;unfold Case.T TT;positivity
  have hn := zero_le_one.trans h.law.one
  have hp := h.dpos
  exact ⟨h.f19 (le_add_of_nonneg_right (by positivity)) (Or.inr (le_add_of_nonneg_left hn)) ho hj,
    fun he => h.f19 le_rfl (Or.inl he) ho hj⟩

end Ready
#print axioms Ready.f19
#print axioms Ready.both
end FH.QG.SH.MF.Tr.R12
