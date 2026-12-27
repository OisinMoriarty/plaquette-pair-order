/-
Admission of a record is unchanged by an integer translation with the phase
carried modulo 256: composition of two point reflections.
-/
import FH.CT_Kernel
import FH.P84S_Focus
import FH.Trials_Tests
open scoped ENNReal
noncomputable section
namespace FH.CT
open FH.P84S (Motion Sign)
open FH.RiskH.Translate (move tag)

def back : Motion := ⟨.turn 0,.turn 0,.turn 0⟩
def forth (a : Site) (j : ℤ) : Motion := ⟨.turn a.1,.turn a.2,.turn j⟩

lemma site_two (a : Site) (j : ℤ) (z : Site) : (forth a j).site (back.site z) = z + a := by
  refine Prod.ext ?_ ?_ <;> simp [forth,back,Motion.site,Sign.idx] <;> ring

lemma action_two (a : Site) (j : ℤ) (A : Action) :
    (forth a j).action (back.action A) = move a j A := by
  have e := site_two a j A.u.x
  obtain ⟨t,⟨x,l,r⟩,f,⟨p,q⟩,k⟩ := A
  simp only [Motion.action,move,Motion.u1]
  dsimp only at e
  rw [e]
  cases f <;> simp [forth,back,Sign.real,Motion.pair,Sign.rev,tag,Motion.face,Motion.fstAxis,Motion.sndAxis,Face.temporal] <;> (try constructor) <;> ring_nf <;> simp

lemma phase_two (c o : ℤ) : (Sign.turn c).axisPhase ((Sign.turn 0).axisPhase o) = SY.offT c o := by
  simp only [Sign.axisPhase,SY.offT,SY.offR]; omega

lemma box_two (a : Site) (j : ℤ) (Q : Box) : (forth a j).box (back.box Q) = SY.shiftBox a j Q := by
  unfold Motion.box SY.shiftBox Motion.phase forth back
  simp only [phase_two,Sign.start,Sign.lower,Sign.flip,Sign.rev,if_true,Bool.not_not]
  congr 1 <;> push_cast <;> ring

theorem slide_admitted {P : Params} {H : ℝ≥0∞} {Q : Box} {r r' : Record} (a : Site) (j : ℤ)
    (lo : ∀ z, r'.wlo (z+a) = r.wlo z) (hi : ∀ z, r'.whi (z+a) = r.whi z)
    (hv : ∀ A ∈ r.acts, A.kind = .half) (ac : r'.acts.Perm (r.acts.map (move a j))) :
    Admitted P H Q r ↔ Admitted P H (SY.shiftBox a j Q) r' := by
  let s : Record := ⟨fun z => r.whi (back.site z),fun z => r.wlo (back.site z),r.acts.map back.action⟩
  have w₁ : back.Walls r s := ⟨fun z => by
    simp only [s,Motion.site_site]; rfl,hv,List.Perm.refl _⟩
  have w₂ : (forth a j).Walls s r' := by
    refine ⟨fun z => ?_,w₁.halves',?_⟩
    · have := site_two a j (back.site z)
      rw [Motion.site_site] at this
      rw [this,lo,hi]; rfl
    · rw [List.map_map]
      exact ac.trans (List.Perm.of_eq (List.map_congr_left fun A _ => (action_two a j A).symm))
  rw [w₁.admitted_iff (P:=P) (H:=H) (Q:=Q),w₂.admitted_iff (P:=P) (H:=H),box_two]
#print axioms slide_admitted
end FH.CT
