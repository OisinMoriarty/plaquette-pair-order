/-
FH.Sc7_Weighted. All actual flags, charges and fixed pins retained in the screened bound.
-/
import FH.Sc7_Kernel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g l q C A Λ r₀ ε : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {L : List ℝ} {f : FreeList → ℝ≥0∞} {Φ : MPot} {X : Fixd}
  {ext : ExtM} {rk : RankRule} {G : Graph} {H : ℝ≥0∞} {Fl : List Flag}
open FH.Tm7 (boosted)
theorem weighted [FHGR.U.Item3] (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4)
    (hc : Q.IsCube) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hn : Tm7.norm ε Φ) (hz : ∀ x m, Φ ∅ x m = 0)
    (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate (boosted P) y.vec Q ≤ l) (hG : FH.GraphOk Q G) (hΛ : 26 ≤ Λ)
    (dl : Q.s ^ (-P.δ) ≤ 1) (ch : ∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge)
    (r1 : 1 ≤ r₀) (flags : FlagsOk P r₀ Q.s Q Fl)
    (hf : ∀ fl, f fl ≤ 1) (a : Light P Q g y.vec Φ ext lam G q A L f)
    (rk : RankRule) (H : ℝ≥0∞) :
    Zw rk P g y.vec Φ ext Q lam G H Fl (fun fl => FHG.skewF y fl * f fl) ≤
      E ((1 + massC (boosted P).τ 49)*Q.vol + l*Q.len+1-A) := by
  have k := kernel p d hg hg1 hy (incident hc h0 h1 hn hz ext G.marks)
    hq hl small large (light_dom hf a rk H Fl)
  unfold Zw ZG
  rw [← mul_assoc]
  have s : (fun fl => (Fl.map fun u => u.prob rk P H ⟨Q,lam,G,fl,false⟩).prod *
      (FHG.skewF y fl * f fl)) = (fun fl => FHG.skewF y fl * priced rk P H Q lam G Fl f fl) := by
    funext fl
    exact mul_left_comm _ _ _
  rw [s]
  refine (mul_le_mul' (fee_le hG (Tm7.fields hy).1 hΛ dl ch r1 flags hg hg1) k).trans ?_
  rw [← BP.E_add]
  exact E_le (le_of_eq (by ring))

#print axioms weighted
end FH.Sc7
