import FH.H22_Pres
import FH.W_WF
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def inward (Q : Box) (G : Graph) (e : Fin G.E) :=
  if (hi G e).In Q then hi G e else lo G e

theorem inward_in (h : Crossing Q G e) : (inward Q G e).In Q := by
  rw [inward]
  split_ifs with a
  · exact a
  · exact by_contra fun b => h (iff_of_false b a)

theorem inward_site (rk : RankRule) (Q : Box) (G : Graph) (e : Fin G.E) :
    (capOf rk Q G e).u.x = (inward Q G e).site := rfl

theorem inward_time (h : CapBase G) (a : rk Q G e ≤ Ms Q.s) :
    |(capOf rk Q G e).t - (inward Q G e).time| ≤ 2 := by
  let v := inward Q G e
  have z : |(baseOf Q v : ℝ) - v.time| ≤ 1 := by
    unfold v inward
    split <;> exact W.base_near Q (h _)
  have b := W.capTime_near Q (baseOf Q v) a
  exact (abs_sub_le _ (baseOf Q v:ℝ) _).trans
    ((add_le_add b z).trans (by norm_num [η]))

theorem signed (h : FH.GraphOk Q G) (e : Fin G.E) :
    |(sneF Q G e:ℝ)| ≤ 1 := by
  have := h.lab e
  exact_mod_cast (show |sneF Q G e| ≤ 1 by rw [abs_le];unfold sneF;split <;> omega)

theorem cap_dn (h : FH.GraphOk Q G) (rk : RankRule) (e : Fin G.E) :
    (capOf rk Q G e).u.dn = sneF Q G e := by
  exact (B.capLetters_spec Q.ph.rev (sneF Q G e) (G.edge e).pe
    (by unfold sneF;have := h.lab e;split <;> omega)).1

theorem open_value (φ : Energy) (h : Crossing Q G e) :
    loose Q G φ e = (sneF Q G e : ℝ) * valueAt φ (inward Q G e) := by
  by_cases a : (G.node (G.edge e).hd).In Q <;>
    by_cases b : (G.node (G.edge e).tl).In Q <;>
    simp [Crossing,loose,atQ,sneF,inward,hi,lo,a,b] at h ⊢

#print axioms inward_time
#print axioms cap_dn
end FH.H22
