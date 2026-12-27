/-
TT: copy of FH.CY_HBoard with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Global site and directed bond translations; no sorting of the sites is assumed.
-/
import FH.TT_HCount
import FH.P_Sym
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

structure Board (d : ℕ) where
  site : Sl d ≃ Sl d
  bond : Bd (FHG.tor d) ≃ Bd (FHG.tor d)
  axis : ∀ p, (bond p).1.2 = p.1.2
  src : ∀ p, bfs (bond p) = site (bfs p)
  dst : ∀ p, bsn (bond p) = site (bsn p)

def Board.rev (a : Board d) : Board d where
  site := a.site.symm
  bond := a.bond.symm
  axis p := by simpa using (a.axis (a.bond.symm p)).symm
  src p := a.site.eq_symm_apply.mpr (by simpa using (a.src (a.bond.symm p)).symm)
  dst p := a.site.eq_symm_apply.mpr (by simpa using (a.dst (a.bond.symm p)).symm)

@[simp] theorem Board.rev_rev (a : Board d) : a.rev.rev = a := rfl

def Board.route (a : Board d) : Route (FHG.tor d) (FHG.tor d) where
  fr := ⟨Finset.univ,Finset.univ,a.site,a.site.symm,fun _ _ => Finset.mem_univ _,
    fun _ _ => Finset.mem_univ _,fun _ _ => a.site.symm_apply_apply _,
    fun _ _ => a.site.apply_symm_apply _⟩
  link := a.bond
  axis := a.axis
  start := a.src
  finish p _ := a.dst p

theorem Board.addressed (a : Board d) (D : Local) (l : Lt (FHG.tor d)) :
    l.X D ⊆ a.route.fr.X := Finset.subset_univ _

theorem Board.letter_back (a : Board d) (D : Local) (l : Lt (FHG.tor d)) :
    a.rev.route.letM (a.route.letM l) = l :=
  Route.letM_back (r':=a.rev.route) rfl (a.addressed D l)

def translateBoard [NeZero d] (hd : 2 ≤ d) (u : HI.Site d) : Board d where
  site := trS d u
  bond := ((lkB d hd).symm.trans (trL d u)).trans (lkB d hd)
  axis p := by
    obtain ⟨p,rfl⟩ := (lkB d hd).surjective p
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  src p := by
    change bfs _ = (trS d u) (bfs p)
    obtain ⟨p,rfl⟩ := (lkB d hd).surjective p
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,lkB_fs,trS]
    rfl
  dst p := by
    change bsn _ = (trS d u) (bsn p)
    obtain ⟨p,rfl⟩ := (lkB d hd).surjective p
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,lkB_sn,trS]
    congr 1
    show p.1 + u + e1 d p.2 = p.1 + e1 d p.2 + u
    abel

#print axioms translateBoard
end FH.CY.GT
