/- The m=0 clause in test 1 at H=∞ is used on the original histories only. -/
import FH.V22_Fresh
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

theorem top_T (h : 0 < P.p₁) (hu : 0 < u) :
    TT P ⊤ u = (u^(-P.γ))^2 * u^3 := by
  rw [TT,amp,ENNReal.top_rpow_of_neg (neg_neg_of_pos h),ENNReal.toReal_zero,
    max_eq_left ((min_le_right _ _).trans (by positivity))]

theorem top_same (p : 0 < P.p₁) (h : High P s H') (hl : 0 < R.s) (hu : R.s ≤ s)
    (hm : netCount R lam = 0) :
    Admitted P ⊤ R lam = Admitted P H' R lam := by
  have a : ¬ Screened P ⊤ R.s := not_le_of_gt ENNReal.ofReal_lt_top
  simp only [Admitted,Passes,test1,test4,test5,test6,test7,h.fin,hm,a,h.test _ hl hu,
    h.scale _ hl hu,top_T p hl,implies_true]

theorem infinite_admission (hr : 8192 ≤ f.r) (hw : w.Q.deep f.x (16*f.r))
    (hl : Admitted c.P c.H w.Q w.wall) (hg : FH.GraphOk w.Q w.G)
    (ok : E17.Support c w fl) (hc : c.H = ⊤)
    (p : 0 < c.P.p₁) (h : High c.P s H') (hs : 2*f.r ≤ s) (rk : RankRule) :
    f.padm rk c.P ⊤ (w.h fl) = f.padm rk c.P H' (w.h fl) := by
  let a (H : ℝ≥0∞) (R : Box) : ℝ≥0∞ :=
    if Admitted c.P H R (candRec rk (w.h fl) R) then 1 else 0
  have he (ph : Phase) (u : ℝ) (hu : u ∈ Set.Icc f.r (2*f.r)) :
      placeE (1/8) u (fun v => a ⊤ (cand ph f.x u v)) =
      placeE (1/8) u (fun v => a H' (cand ph f.x u v)) := by
    refine congrArg (_ * ·) (lintegral_congr_ae ?_)
    filter_upwards [at_top_net hr hw hl hg ok hc hu ph rk] with v m
    have hq : 0 < (cand ph f.x u v).s := by change 0 < u;linarith [hu.1]
    simp only [a,top_same p h hq (hu.2.trans hs) m]
  change f.avg (a ⊤) = f.avg (a H')
  unfold Flag.avg
  refine tsum_congr fun ph => ?_
  split_ifs
  · exact congrArg (_ * ·) (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Icc (he ph)))
  · rw [he ph _ ⟨le_rfl,by linarith⟩]

#print axioms top_same
#print axioms infinite_admission
end FH.V22
