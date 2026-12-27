/-
Reference side D at a parameter known to lie in the window of d. No enlargement of the parameter window is needed.
-/
import FH.C13_Twice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

open FH.RiskC
variable [FHGR.U.Item3]

theorem tor_reference (c : C10zS rk M) (l : RefInclusive rk M)
    (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) (hCK : 0 < CK) :
    ∃ t : Thr, ∃ u₀ : ℝ, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) D,
      u₀ ≤ d → (d:ℝ) ≤ D → D ≤ 2*d →
      FHGR.U.Hyp9 rk M F q s₀ CK μ m d d →
      Delta ((d:ℝ)^(-(1:ℝ))/3) (Pref M F q μ D)
        (M.pref F q μ (stop F q d) FHG.Fld.zero 0) := by
  obtain ⟨Cl,cl,l⟩ := l
  obtain ⟨t1,l⟩ := l F hF hτ s₀
  obtain ⟨C,t2,c⟩ := c Cl cl F hF hτ
  obtain ⟨b,hb⟩ := eventually_atTop.1 (tails C hF zero_le_one)
  obtain ⟨a,ha⟩ := last_ref hF hCK
  refine ⟨t1.sup t2,max (max a b) (max 1 (Real.exp 1)),fun q hq μ m d D hu dd hz h => ?_⟩
  simp only [max_le_iff] at hu
  have hr := R0_pos hq
  have d0 := (Nat.cast_nonneg (α:=ℝ) d)
  have d1 : 1 ≤ Real.log (2+(d:ℝ)) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [hu.2.2])
  refine hb d hu.1.2 q M μ 0 FHG.Fld.zero _ hr (stop_le hF hr d0 d1 dd) ?_
  intro i hi _
  refine c q hq.right μ m d i 0 hu.2.1 h.2.1 h.2.2.1 le_rfl zero_le_one ?_
  intro k hk
  obtain ⟨hi,hk⟩ := ha d D q hu.1.1 dd hz hr k (hk.trans_lt hi)
  exact l q hq.left μ m d k hu.2.1 h.2.1 h.2.2.1 hi (h.2.2.2.mono hk)

#print axioms tor_reference
end FH.C13
