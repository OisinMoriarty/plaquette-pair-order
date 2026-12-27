/- Trim only large trials. On each remaining reserve use the unchanged experiment, including at infinite input price. -/
import FH.V22_Cost
import FH.V22_Reserve
import FH.U_B8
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

theorem infinite_trial (hr : 8192 ≤ f.r) (hw : w.Q.deep f.x (16*f.r))
    (hl : Admitted c.P c.H w.Q w.wall) (hg : FH.GraphOk w.Q w.G)
    (ok : E17.Support c w fl) (hc : c.H = ⊤)
    (p : 0 < c.P.p₁) (h : High c.P s H') (hs : 2*f.r ≤ s) (rk : RankRule) :
    f.prob rk c.P c.H (w.h fl) = f.prob rk c.P H' (w.h fl) := by
  have r : 0 < f.r := by linarith
  unfold Flag.prob
  rw [hc,infinite_admission hr hw hl hg ok hc p h hs rk,top_T p r,h.scale _ r (by linarith)]

theorem trial_same (hf : X.Ok) (a : SameP (XF X Cs ps).P₀ c.P)
    (hr : 8192 ≤ f.r) (hw : w.Q.deep f.x (16*f.r))
    (hl : Admitted c.P c.H w.Q w.wall) (hg : FH.GraphOk w.Q w.G)
    (ok : E17.Support c w fl) (hc : Broad c) (ho : c.Hact ≤ c.H) (hd : 1 < c.D)
    (ht : f.r ≤ cut (XF X Cs ps) c ^ 2) (rk : RankRule) :
    f.prob rk c.P c.H (w.h fl) = f.prob rk c.P (raised (XF X Cs ps) c).H (w.h fl) := by
  have v := high_span hf a hd
  have r : 0 < f.r := by linarith
  have p : 0 < c.P.p₁ := by rw [a.2.2.2.2.2.1];exact hf.x.g12.1
  have s : 2*f.r ≤ span (XF X Cs ps) c :=
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
      (cut_lt (by linarith) _)
  by_cases z : c.H = ⊤
  · exact infinite_trial hr hw hl hg ok z p v s rk
  have y := high hf a hd z (hc.trans ho)
  have t : span (XF X Cs ps) c ≤ c.D :=
    Real.rpow_le_self_of_one_le hd.le (power_lt (Cs:=Cs) (ps:=ps) hf).2.le
  exact High.prob ⟨z,fun _ k b => y.test _ k (b.trans t),
    fun _ k b => y.scale _ k (b.trans t)⟩ v r s rk _

#print axioms trial_same
end FH.V22
