import FH.P84T_Shell
import FH.P84T_Phase
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical FH.RiskH.Translate
open FHG.Anchor
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {P : Params} {H : ℝ≥0∞}
  {F : FHG.Flag} {Fl : List FHG.Flag} {r₀ rm : ℝ} {h : FHG.THist}

def atlas (g : FHGR.U.GraphOkT d J G) := full (FHG.Anchor.ok g)

theorem atlas_ok (g : FHGR.U.GraphOkT d J G) (u : Inner d J Q) :
    FHGR.U.GraphOk Q (atlas g) :=
  valid (FHG.Anchor.ok g) (rooted G) u

theorem move_zero (x : Action) : move 0 0 x = x := by
  have t : tag 0 0 x.f x.foot = x.foot := by cases x.f <;> simp [tag]
  simp [move,t]

theorem atlas_caps (g : FHGR.U.GraphOkT d J G) (u : Inner d J Q) :
    (FHG.capsOf actual Q (atlas g)).Perm (FHG.capsOf actual Q (FHG.liftG d J G)) := by
  have p := transport (paired (FHG.Anchor.ok g) (rooted G) u).chart
  rw [zero_shift,show move 0 0 = id from funext move_zero,List.map_id] at p
  exact p

def read (A : FHG.Graph) (h : FHG.THist) (Q : Box) : Record :=
  ⟨wordAt h.lift.w h.lift.acts Q.t0,wordAt h.lift.w h.lift.acts Q.t1,
    FHG.halves Q h.liftFl ++ FHG.capsOf actual Q A⟩

theorem atlas_admission (g : FHGR.U.GraphOkT h.d h.J h.G) (u : Inner h.d h.J Q) :
    Admitted P H Q (read (atlas g) h Q) ↔ Admitted P H Q (h.rec' actual Q) := by
  have k : Related Q 0 0 (h.rec' actual Q) (read (atlas g) h Q) := by
    refine ⟨fun x _ => by simp [read,FHG.THist.rec'],fun x _ => by simp [read,FHG.THist.rec'],?_⟩
    rw [show move 0 0 = id from funext move_zero,List.map_id]
    exact List.Perm.append_left _ (atlas_caps g u)
  simpa only [zero_shift] using (admission (P:=P) (H:=H) k)

theorem atlas_flag (g : FHGR.U.GraphOkT h.d h.J h.G)
    (z : FHG.FlagsOkT r₀ rm h.d h.J Fl) (f : F ∈ Fl) (r : 256 ≤ r₀) :
    F.probR P H (read (atlas g) h) = F.probR P H (h.rec' actual) := by
  have p : relocate 0 0 F = F := by
    have v : point 0 0 = 0 := by ext <;> simp [point]
    have e (ph : Phase) : adjust 0 ph = ph := by simp [adjust]
    simp [relocate,v,e]
  have size := r.trans (z.scale _ f).1
  have y : F.padmR P H (read (atlas g) h) = F.padmR P H (h.rec' actual) := by
    unfold FHG.Flag.padmR
    conv_lhs => arg 1; rw [← p]
    apply mean (by linarith)
    intro Q hQ
    obtain ⟨ph,s,v,hs,hv,rfl⟩ := hQ
    simp only [zero_shift,atlas_admission g (placed z f size hs hv ph)]
  simp only [FHG.Flag.probR,y]

theorem atlas_list (g : FHGR.U.GraphOkT h.d h.J h.G)
    (z : FHG.FlagsOkT r₀ rm h.d h.J Fl) (r : 256 ≤ r₀) :
    (Fl.map fun e => e.probR P H (read (atlas g) h)).prod =
      (Fl.map fun e => e.probR P H (h.rec' actual)).prod :=
  congrArg List.prod (List.map_congr_left fun _ f => atlas_flag g z f r)

#print axioms atlas_ok
#print axioms atlas_caps
#print axioms atlas_admission
#print axioms atlas_flag
#print axioms atlas_list
end P84T
