/-
  The bottom-cell estimate integrates all Poisson factors directly, including uncut cells straddling multiple field faces.
-/
import FH.SH_WCrude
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
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {V : ℝ}

def bottomC (X : FHG.Fix3) (Cs ps V : ℝ) :=
  2 * X.X.P₀.τ * Cs + 3 + V + 4224 * X.X.P₀.τ + |ps| + Cs

theorem bottomC_nn (X : FHG.Fix3) (hc : 0 ≤ Cs) (ps : ℝ) (hv : 0 ≤ V) :
    0 ≤ bottomC X Cs ps V := by
  have := X.X.P₀.hτ
  unfold bottomC; positivity

theorem Setup.minimum (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs)
    (hv : Ceiling F V) (hl : 1 ≤ Q.len) :
    Bound rk c G F Q (mesh 0) ((c.P.p + bottomC X Cs ps V)*Q.vol) := by
  intro hg Fl hf lam E _ _
  have hr : (mesh 0:ℝ) < c.r₀ := by
    have t := bare_limit h.prior
    norm_num [mesh,b₀]
    linarith [h.df]
  have hn := small_flags hf h.paper.hk (Nat.cast_nonneg _) hr
  subst Fl
  have hl' : Q.t0 < Q.t1 := by unfold Box.t1;linarith
  have ht := c.P.hτ
  let A := er (Real.exp ((2 * X.X.P₀.τ * Cs + 3 + V) * Q.vol))
  have hh := HX.Cu.exp_sum (eventCap c.P Q) hl' (by positivity) (event_sum c.P Q) A
  rw [mass_eq]
  refine le_trans ?_ (hh.trans ?_)
  · refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e =>
      setLIntegral_mono' (Sx_meas Q.t0 Q.t1 n) fun ts hts => ?_
    have hx : ∀ y ∈ lst ts e, Q.t0 < y.1 ∧ y.1 < Q.t1 := by
      intro y hy
      rw [lst,List.mem_ofFn'] at hy
      obtain ⟨i,rfl⟩ := hy
      exact hts.2 i
    have hm := h.crude_pt hc hg hv hl E lam hx
    rw [List.map_ofFn,List.prod_ofFn] at hm
    exact hm
  · unfold A
    rw [er_exp,FH.F4.card_sites,show Q.t1-Q.t0 = Q.len by unfold Box.t1; ring,h.same.1]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hp : 0 ≤ c.P.p + |ps| + Cs := by
      linarith [(abs_le.mp (h.windows hc).2).1,neg_le_abs ps]
    unfold bottomC Box.vol
    have hv' := mul_nonneg hp (volume_nn Q)
    unfold Box.vol at hv'
    linarith only [hv']

#print axioms Setup.minimum
end FH.QG.SH.MF
