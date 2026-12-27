/-
  The actual marked kernel is dominated by the history kernel whenever full edge tilts are paid and flags are absent.
-/
import FH.SH_PGrade
import FH.N8_Models
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ}

theorem prescribed (hw : Unrestr Q lam) (G : Graph) :
    ∀ a ∈ presG Q lam G, (∀ u ∈ a.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ a.t ∧ a.t ≤ Q.t1 := by
  rw [no_caps (show plain lam from fun x hx => (hw x hx).1)]
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,h₁,h₂,h₃,_⟩ := hw x hx
    exact ⟨fun _ hy => by rw [List.mem_singleton.mp hy];exact h₁,h₂.le,h₃.le⟩
  · exact ⟨node_o h,(node_t h).1.le,(node_t h).2.le⟩

theorem net_nonpos {r : Fin G.E → ℝ} (h : ∀ e, Full Q G e → r e ≤ (G.edge e).charge) :
    net Q G r ≤ 0 := by
  classical
  unfold net
  exact Finset.sum_nonpos fun e _ => by split_ifs with he
                                        · exact sub_nonpos.mpr (h e he)
                                        · exact le_rfl

theorem empty_le (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (b : Fin 3 → ℝ)
    (hr : ∀ e, Full Q G e → displacement G b e ≤ (G.edge e).charge) :
    mass Q (cash rk c E Q lam G [] (fixed c.P G b)) ≤
      kernel c.P c.g b (PhiOnM c.Φ Q E G.marks) Q lam.wlo lam.whi (presG Q lam G) := by
  have h₁ := pow_le_one₀ (g_nonneg c) (g_le c) (n:=nSrc Q G)
  have h₂ := net_nonpos hr
  have h₃ : edgeX Q 1 G (fun _ => b) ≤ charges Q G := sub_nonpos.mp (by
    rw [net_eq] at h₂
    exact h₂)
  rw [fixed_mass rk c E Q hp]
  unfold Zw ZG kernelF
  simp only [List.map_nil,List.prod_nil,List.sum_nil,add_zero,mul_one,FH.er]
  rw [ENNReal.ofReal_mul (pow_nonneg (g_nonneg c) _),← mul_assoc,← mul_assoc,
    mul_right_comm _ (er (c.g ^ _)),er_exp]
  refine mul_le_of_le_one_left' (mul_le_one' (ENNReal.ofReal_le_one.mpr ?_) (ENNReal.ofReal_le_one.mpr h₁))
  apply Real.exp_le_one_iff.mpr
  change -charges Q G + edgeX Q 1 G (fun _ => b) ≤ 0
  linarith

#print axioms prescribed
#print axioms empty_le
end FH.QG.SH.MF
