import FH.H22_Cash
import FH.Fin_Tiles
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

open FH.Fin

theorem feet (h : Admitted c.P c.H Q lam) : FeetOn Q lam :=
  feetOn_of_wf _ h.1 (by rw [h.2.1];simp)

theorem acts_count (h : Q.OnLattice) (a : FeetOn Q lam) (j : ℕ) :
    ∑ T ∈ tilesAt j, KP Q lam T = lam.acts.length := by
  simp only [FH.Fin.KP_eq,onSum_level h lam a]
  simp

theorem acts_length (h : Q.IsCube) (a : Admitted c.P c.H Q lam) :
    (lam.acts.length:ℝ) ≤ Q.s^(2+3*c.P.σ) := by
  have m := a.2.2.2.1
  rw [test2,acts_count h.1 (feet a)] at m
  simpa [tol₀] using m

theorem site_level (h : Q.OnLattice) (z : Site → ℝ)
    (f : Face) (hf : f.temporal = true) (j : ℕ) :
    (∑ T ∈ tilesAt j, if T.f = f then siteSum Q z T else 0) = ∑ x ∈ Q.sites, z x := by
  rw [sum_tilesAt,Finset.sum_eq_single_of_mem f (Finset.mem_univ _)
    (fun b _ hne => Finset.sum_eq_zero fun _ _ => if_neg hne)]
  simp only [if_true]
  exact siteSum_level h _ _ hf _

theorem site_count (h : Q.OnLattice) (f : Face) (hf : f.temporal = true) (j : ℕ) :
    (∑ T ∈ tilesAt j, if T.f = f then ((T.sites Q).card:ℝ) else 0) = Q.sites.card := by
  simpa [siteSum] using site_level h (fun _ => 1) f hf j

#print axioms acts_length
#print axioms site_count
end FH.H22
