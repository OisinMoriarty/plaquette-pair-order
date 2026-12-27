/- No atom at the upper time face of a sampled flag placement. This is needed only for the top-price branch. -/
import FH.V22_Normal
import FH.Cn17_FirstThree
import FH.SH_ITrials
import FH.SH_YMoments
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

theorem fresh_top (ph : Phase) (x₃ : V3) (u y : ℝ) :
    ∀ᵐ v : V3, y ≠ (cand ph x₃ u v).t1 := by
  let d := if 0 < u then u else 1
  have p : ∀ᵐ s : ℝ, s ≠ y-x₃.2.2+u/2-d := by
    rw [ae_iff]
    simp
  have p₂ : ∀ᵐ s : ℝ × ℝ, s.2 ≠ y-x₃.2.2+u/2-d :=
    Measure.quasiMeasurePreserving_snd.ae p
  have p₃ : ∀ᵐ v : V3, v.2.2 ≠ y-x₃.2.2+u/2-d :=
    Measure.quasiMeasurePreserving_snd.ae p₂
  filter_upwards [p₃] with v hv h
  apply hv
  change y = x₃.2.2 + v.2.2 - u/2 + d at h
  linarith

theorem no_ties (ph : Phase) (x₃ : V3) (u : ℝ) (G : Graph) (fl : FreeList) :
    ∀ᵐ v : V3, BP.fresh (cand ph x₃ u v) G ∧ ∀ i, fl.2.1 i ≠ (cand ph x₃ u v).t1 :=
  (ae_all_iff.mpr fun _ => fresh_top _ _ _ _).and (ae_all_iff.mpr fun _ => fresh_top _ _ _ _)

theorem at_top_net (hr : 8192 ≤ f.r) (hw : w.Q.deep f.x (16*f.r))
    (hl : Admitted c.P c.H w.Q w.wall) (hg : FH.GraphOk w.Q w.G)
    (ok : E17.Support c w fl) (hc : c.H = ⊤)
    (hu : u ∈ Set.Icc f.r (2*f.r)) (ph : Phase) (rk : RankRule) :
    ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
      netCount (cand ph f.x u v) (candRec rk (w.h fl) (cand ph f.x u v)) = 0 := by
  have he : w.Q.deep f.x (1.3*f.r+17) := by
    intro p hp
    refine hw ?_
    obtain ⟨x,y,z⟩ := hp
    exact ⟨by linarith,by linarith,by linarith⟩
  refine (ae_restrict_iff' (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).2 ?_
  filter_upwards [no_ties ph f.x u w.G fl] with v hv m
  have r := (BP.trial_box ph hr he hu m).2
  exact E17.net_ok r.sub hv.1 (fun a ha e _ => r.old hl.1 hl.2.1 a ha e)
    hg ok.ok hv.2 (ok.pin hc).1 (ok.pin hc).2 rk

#print axioms fresh_top
#print axioms at_top_net
end FH.V22
