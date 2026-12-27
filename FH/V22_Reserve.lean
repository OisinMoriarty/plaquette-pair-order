/- The total reward on reserves larger than t² is bounded by volume divided by t³. -/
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

def keepTrial (t : ℝ) (f : Flag) : Bool := decide (f.r ≤ t^2)
def trimmed (t : ℝ) (w : Wit) : Wit := {w with Fl := w.Fl.filter (keepTrial t)}
def dropped (t : ℝ) (w : Wit) := w.Fl.filter fun f => !keepTrial t f

theorem flags_sub {l : List Flag} (h : FlagsOk P s d Q Fl) (hl : l.Sublist Fl) :
    FlagsOk P s d Q l :=
  ⟨fun _ hf => h.scale _ (hl.subset hf),fun _ hf => h.inside _ (hl.subset hf),
    h.disj.sublist hl,fun _ hf => h.coef _ (hl.subset hf),fun _ hf => h.law _ (hl.subset hf)⟩

theorem reserve (hf : FlagsOk P s d Q Fl) (hd : 1 ≤ d) (hδ : 0 ≤ P.δ) (ht : 1 ≤ t)
    (hr : ∀ f ∈ Fl, t^2 ≤ f.r) : premium Fl ≤ Q.vol/t^3 := by
  have pt : 0 < t := by linarith
  have rp (i : Fin Fl.length) : 0 < (Fl.get i).r := (sq_pos_of_pos pt).trans_le (hr _ (Fl.get_mem i))
  have g := BR.pack (Finset.univ : Finset (Fin Fl.length)) (fun i => (Fl.get i).x)
    (fun i => 16 * (Fl.get i).r) (fun _ => 1) Q.set (fun _ => 1)
    (fun i _ => by have := rp i;positivity)
    (fun i _ j _ hne => by
      have hdis := hf.disj
      rw [List.pairwise_iff_get] at hdis
      rcases lt_or_gt_of_ne hne with h'|h'
      · exact hdis i j h'
      · exact (hdis j i h').symm)
    (fun i _ => hf.inside _ (Fl.get_mem i)) (fun _ _ _ _ => le_rfl)
  simp only [one_mul,lintegral_one,Measure.restrict_apply_univ,show volume Q.set = er Q.vol from BR.boxSet_vol Q] at g
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := rp i; positivity),
    ENNReal.ofReal_le_ofReal_iff (volume_nn Q)] at g
  rw [le_div_iff₀ (by positivity),mul_comm,premium,BR.list_sum_fin,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => slice_single ht (hr _ (Fl.get_mem i)) ?_) g
  linarith [(hf.coef _ (Fl.get_mem i)).2,Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr hδ)]

#print axioms reserve
end FH.V22
