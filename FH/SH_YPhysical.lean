/-
  The exact inserted exponential is the sum of the physical centered currents, with the full-edge convention of the parent box.
-/
import FH.SH_YVolumes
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
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

def logbook (h : MHist) := allActs h.pres h.fl.2.1 h.fl.2.2

def current (P : Params) (h : MHist) (β : Subfield) : ℝ :=
  aggregate h.Q h.G (flow β h.G) +
    ((lst h.fl.2.1 h.fl.2.2).map (horizontal β)).sum +
    vertical P β h.Q h.lam.wlo (logbook h)

def reading (P : Params) (h : MHist) (R : Box) (b : Vec) := current P h (step R b)

def Boxes.reads (t : Boxes ι) (P : Params) (h : MHist) :=
  ∑ i ∈ t.I, reading P h (t.R i) (t.z i)

theorem Boxes.change_eq (t : Boxes ι) (P : Params) (Q : Box) (G : Graph)
    (hp : plain lam) (fl : FreeList) :
    change P (currentField P G t.val) t.b Q lam (lst fl.2.1 fl.2.2) =
      t.reads P ⟨Q,lam,G,fl,false⟩ := by
  have he : logbook ⟨Q,lam,G,fl,false⟩ = events lam Q G (lst fl.2.1 fl.2.2) := by
    simp only [logbook,MHist.pres,Bool.false_eq_true,if_false,no_caps hp,events_eq]
  unfold change work reads reading current
  dsimp only [currentField]
  rw [t.edges,t.jumps,he]
  rw [show ∀ x y z : ℝ, x + y - z = x + (y-z) by intros;ring,t.vert_diff]
  simp only [Finset.sum_add_distrib,part]
  ring

theorem Boxes.mass_eq (t : Boxes ι) (rk : RankRule) (c : Case) (E : ExtM) (Q : Box)
    (hp : plain lam) (G : Graph) (Fl : List Flag) :
    mass Q (cash rk c E Q lam G Fl (currentField c.P G t.val)) =
    Zw rk c.P c.g t.b c.Φ E Q lam G c.H Fl (fun fl =>
      er (Real.exp (t.reads c.P ⟨Q,lam,G,fl,false⟩))) := by
  rw [mass_change rk c E Q hp G Fl _ t.b]
  simp only [t.change_eq _ _ _ hp]

#print axioms Boxes.mass_eq
end FH.QG.SH.MF
