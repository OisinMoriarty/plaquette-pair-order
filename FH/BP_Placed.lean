/-
FH.BP_Placed. At least half the shifts meet all placement conditions, uniformly over phases.
-/
import FH.BP_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u C D k s : ℝ} {Q : Box} {G : Graph} {fl : FreeList} {P : Params}

theorem enough (hu : 0 < u) (hc : 0 < C) (hd : 0 ≤ D) (hk : 0 < k)
    (h : D/k ≤ u) (b : 8*24576*4*C*k^3 ≤ u^s) :
    4*C*D^3*(24576/u)/u^(2+s) ≤ 1/8 := by
  have t := pow_le_pow_left₀ hd ((div_le_iff₀ hk).mp h) 3
  rw [Real.rpow_add hu,Real.rpow_two]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*C*(u*k)^3*(24576/u) := by gcongr
    _ = 1/8*(u^2*(8*24576*4*C*k^3)) := by field_simp
    _ ≤ _ := by gcongr

theorem few_cost (hu : 0 < u) (hc : 0 < C) (hd : 0 ≤ Q.s) (hk : 0 < k)
    (h : Q.s/k ≤ u) (b : 8*24576*4*C*k^3 ≤ u^P.σ)
    (ph : Phase) (z : V3) (room : ∀ v ∈ shifts u, Room Q (cand ph z u v))
    (g : FH.GraphOk Q G) (cp : Cheap Q G C fl) :
    Cover u (1/8) (fun v => burden Q (cand ph z u v) G fl ≤ u^(2+P.σ)) := by
  have a := cost_bound hu ph z room g cp
  exact (a.markov (fun _ _ => burden_nonneg ..)
    (show 0 < u^(2+P.σ) by positivity)).raise (enough hu hc hd hk h b)

theorem placed (hu : 8192 ≤ u) (hc : 0 < C) (hd : 2 ≤ Q.s) (hk : 0 < k)
    (h : Q.s/k ≤ u) (b : 8*24576*4*C*k^3 ≤ u^P.σ)
    (ph : Phase) (z : V3) (room : ∀ v ∈ shifts u, Room Q (cand ph z u v))
    (g : FH.GraphOk Q G) (cp : Cheap Q G C fl)
    (hB : 0 < P.B) (hs : (P.B:ℝ) ≤ u) (cube : Q.IsCube) (d : 128*(C+300) ≤ Q.s) :
    Cover u (1/2) (fun v => Suitable P Q (cand ph z u v) G fl) := by
  have a := excludes hu ph z
  have r := fresh_shift (by linarith : 0 < u) ph z G
  have c := clear_shift hB hs cube hd cp d ph z
  have f := few_cost (P:=P) (by linarith : 0 < u) hc (by linarith : 0 ≤ Q.s) hk h b ph z room g cp
  exact (((a.both r).both c).both f).weaken
    (fun _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2,e.2⟩) |>.raise (by norm_num)
#print axioms placed
end FH.BP
