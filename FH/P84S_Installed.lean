/-
Boundary safeguard for the first veto condition. A free event at the
end of a half-open failed interval would exchange the excluded and
included endpoints. Such a free event cannot share a site and time
with one of the marks installed by the kernel.
-/
import FH.P84S_Spatial
import FH.P84S_Markers
import FH.R6_Loc
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S

namespace Boundary
def pulse (s : ℝ) := s ∈ Set.Ico (1:ℝ) 2
def free (s : ℝ) (a : Ac 4) (x : Pl 4) :=
  isMk a = false → (tu a x).isSome = true → ¬pulse s
def v : EvT 4 :=
  ⟨.pin (1,1) .e .c,evo_mem.mpr ⟨by norm_num [Box.sites,FHG.tbox],rfl⟩⟩
def m : Motion := ⟨.keep,.keep,.turn 3⟩
/-- A single legal free event disproves unconditional transport of
the first veto test against a half-open pulse. -/
theorem endpoint : free 2 (.inl v) (tp 4 (1,1)) ∧
    ¬free (m.t.real 2) (m.ac (.inl v)) (m.pl (tp 4 (1,1))) := by
  constructor
  · intro _ _ h
    exact lt_irrefl _ h.2
  · intro h
    apply h (m.ac_isMk _)
    · exact at_iff.mpr ⟨_,m.mem_uo.mpr List.mem_cons_self,rfl⟩
    · change (3:ℤ) - (2:ℝ) ∈ Set.Ico (1:ℝ) 2
      norm_num
end Boundary

variable {d J : ℕ} [NeZero d] [NeZero J]
    {G H : Finset (MkB d J)} {ω : Hs d}

def Installed (ω : Hs d) (G : Finset (MkB d J)) : Prop :=
  ∀ a ∈ unB G, a ∈ acs ω

theorem Installed.mono (h : Installed ω G) (s : H ⊆ G) : Installed ω H := by
  intro a ha
  obtain ⟨z,hz,e⟩ := mem_unB.mp ha
  exact h a (mem_unB.mpr ⟨z,s hz,e⟩)

theorem Installed.glued (Q : Box) (G : Finset (MkB d J)) (e : ExB d J)
    (c : Lin Q J d) (t : Fin c.1.1 → ℝ) : Installed (glu Q G e c t) G := by
  intro a ha
  exact mem_glu.mpr (.inr (List.mem_append_right _ ha))

theorem Installed.selected (X : Finset Cell) (mk : FHG.Marks) (ω : Hs d) :
    Installed ω (P84S.selected d J X mk) := by
  classical
  intro a ha
  obtain ⟨z,hz,e⟩ := mem_unB.mp ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  cases e

theorem Installed.no_free {ν : HB d J} (h : Installed ν.1 G) {x : Pl d}
    {t : {t : ℝ // 0 < t ∧ t < J}} {a b : Letter} {s : ℤ}
    (hm : MkB.un x t a b s ∈ G)
    {v : Ac d} (hv : (t.1,v) ∈ acs ν.1) (ht : (tu v x).isSome = true) :
    isMk v = true := by
  obtain ⟨u,hu,e⟩ := at_iff.mp ht
  have hi := h (t.1, .inr ([(x,a,b)],some s,decide (s ≠ 0))) (mem_unB.mpr ⟨_,hm,rfl⟩)
  rw [same_act hv hi hu List.mem_cons_self e]
  rfl
end FH.P84S
#print axioms FH.P84S.Boundary.endpoint
#print axioms FH.P84S.Installed.glued
#print axioms FH.P84S.Installed.selected
#print axioms FH.P84S.Installed.no_free
