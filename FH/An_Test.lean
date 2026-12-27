/-
FH.An_Test. A normalized test on all graphs is equivalent to the original test on tail-rooted representatives, retaining every winding.
-/
import FH.An_Valid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {P : Params} {H : ℝ≥0∞} {rk : FHG.RankRule}
  {g r₀ rm Ct ct : ℝ} {y : FHG.Fld} {Φ : FHG.MPot}

def window (h : THist) (rk : FHG.RankRule) (Q : Box) : Record :=
  ⟨wordAt h.lift.w h.lift.acts Q.t0, wordAt h.lift.w h.lift.acts Q.t1,
    FHG.halves Q h.liftFl ++ FHG.capsOf rk Q (liftWindow h.d h.J h.G)⟩

def rootedTest (h : THist) (rk : FHG.RankRule) (Q : Box) : Record :=
  window {h with G := anchorG h.G} rk Q

theorem translated (rk : FHG.RankRule) (G : FHG.Graph) (v : Fin G.E → Site × ℝ)
    (d J : ℕ) (w : Word) (fl : FreeList) :
    rootedTest ⟨d,J,w,shifted G v,fl⟩ rk = rootedTest ⟨d,J,w,G,fl⟩ rk := by
  funext V
  simp only [rootedTest, invariant]

theorem at_root (h : THist) (rk : FHG.RankRule) (hg : Rooted h.G) :
    rootedTest h rk = window h rk := by
  funext V
  simp only [rootedTest,identity hg]

def charge (test : THist → FHG.RankRule → Box → Record) (rk : FHG.RankRule)
    (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : FHG.Fld) (Φ : FHG.MPot)
    (d J : ℕ) (G : FHG.Graph) (Fl : List FHG.Flag) :=
  ZT P g y Φ d J G (fun h => (Fl.map fun F => F.probR P H (test h rk)).prod)

theorem charge_eq (d J : ℕ) (G : FHG.Graph) (Fl : List FHG.Flag) :
    charge rootedTest rk P H g y Φ d J G Fl =
      charge window rk P H g y Φ d J (anchorG G) Fl := by
  unfold charge ZT
  rw [same_edge]
  rfl

def TestBound (ok : FHG.Graph → Prop) (test : THist → FHG.RankRule → Box → Record)
    (rk : FHG.RankRule) (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : FHG.Fld) (Φ : FHG.MPot)
    (r₀ rm Ct ct : ℝ) (d J : ℕ) : Prop :=
  ∀ (G : FHG.Graph) (Fl : List FHG.Flag), FHGR.U.GraphOkT d J G → ok G → FlagsOkT r₀ rm d J Fl →
    charge test rk P H g y Φ d J G Fl ≤
      er (Real.exp (Ct * G.E - ct * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum)) * FHG.Zper P g y Φ d J

theorem corrected_iff :
    TestBound (fun _ => True) rootedTest rk P H g y Φ r₀ rm Ct ct d J ↔
    TestBound Rooted window rk P H g y Φ r₀ rm Ct ct d J := by
  constructor
  · intro a G Fl hg ht hf
    have k := a G Fl hg trivial hf
    rw [charge_eq,identity ht] at k
    exact k
  · intro a G Fl hg _ hf
    rw [charge_eq]
    exact a (anchorG G) Fl (ok hg) (rooted G) hf

theorem corrected_of_unrestricted
    (h : TestBound (fun _ => True) window rk P H g y Φ r₀ rm Ct ct d J) :
    TestBound (fun _ => True) rootedTest rk P H g y Φ r₀ rm Ct ct d J :=
  corrected_iff.mpr (fun G Fl hg _ hf => h G Fl hg trivial hf)

#print axioms translated
#print axioms at_root
#print axioms charge_eq
#print axioms corrected_iff
#print axioms corrected_of_unrestricted
end FHG.Anchor
