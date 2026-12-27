import FH.H22_Last
import FH.ER_CmpD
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

open FHE
def depth (c : Case) := lastLevel c.P.B c.D
def ideal (c : Case) (w : Wit) (f : Vec → ℝ) :=
  FH.pairJ (V22.wallTrace c w) f (depth c)

def limitWall (l : FluxSys) (f : Vec → ℝ) :=
  limUnder atTop fun j => FHE.pairJ (toF l) j f

theorem ideal_lim (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (u : FixOk Y) (a : V22.Regular cs) {l : FluxSys} (x : V22.Trace cs ws l N)
    {f : Vec → ℝ} (p : Smooth f) :
    Tendsto (fun m => ideal (cs m) (ws m) f) atTop (𝓝 (limitWall l f)) := by
  simp_rw [ideal,pair_eq]
  refine last_lim u.g11.1 (fun m => amp_pos _ _ (one_pos.trans (a.large m)))
    (FH.U.hyp_a r.normal.sq.old u) (FH.U.lastLevel_top r.normal.sq.old u)
    ?_ ?_ ?_ ((addF _).mp x.add) ?_ p
  · intro m
    refine le_trans (le_of_eq ?_) (V22.wall_level r a m)
    unfold E15sum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_ta]; congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    let b := V22.wallTrace (cs m) (ws m) (tl P)
    change min _ (((2:ℝ)^j)⁻¹ * |b| / (cs m).a) = min _ (|b| / ((cs m).a * 2^j))
    congr 1
    rw [div_mul_eq_div_div_swap,inv_mul_eq_div]
  · exact fun j P => x.lim _ j _ _ (tl_vld P).1 (tl_vld P).2
  · intro m
    apply (addF _).mp
    intro ff j k r1 a1 a2
    rw [V22.wall_add r m ⟨ff,j,k,r1⟩ a1 a2]
    simp [kids]
    ring
  · have z := x.levels
    rw [(r.normal.sq.old.pri 0).same.2.2.1] at z
    exact E14_eq z

#print axioms ideal_lim
end FH.H22
