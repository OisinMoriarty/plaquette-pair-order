/-
The local history relation compares the two one-sided letters (swapped
in time), and every complete action at a tested site. The associated
mark set need only agree at the observed cells. All its unit actions
are installed.
-/
import FH.P84S_Limits
import FH.P84S_Profile
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d] [NeZero J]
    {S T : Finset (RC d J)} {x : Pl d} {t : ℝ} {a : Ac d}

namespace Motion
variable (m : Motion)

theorem at_ac : (tu (m.ac a) (m.pl x)).isSome = true ↔ (tu a x).isSome = true := by
  rw [at_iff,at_iff]
  constructor
  · rintro ⟨u,hu,ex⟩
    exact ⟨m.unit u,by simpa only [m.ac_ac] using m.mem_uo.mpr hu,
      (congrArg m.pl ex).trans (m.pl_pl _)⟩
  · rintro ⟨u,hu,ex⟩
    exact ⟨m.unit u,m.mem_uo.mpr hu,congrArg m.pl ex⟩

structure Patch (x : Pl d) (t : ℝ) (ω ω' : Hs d) : Prop where
  words : ends ω' (m.pl x) (m.t.real t) = m.pair (ends ω x t)
  events : ∀ a, (tu a x).isSome = true → ((t,a) ∈ acs ω ↔ m.actP (t,a) ∈ acs ω')

def Match (S : Finset (RC d J)) (ω ω' : Hs d) : Prop :=
  ∀ x (t : ℝ), 0 < t → t < J → 0 < m.t.real t → m.t.real t < J →
    cellR (x,t) ∈ S → m.Patch x t ω ω'

structure HR (S : Finset (RC d J)) (p p' : HB d J × Finset (MkB d J)) : Prop where
  hist : m.Match S p.1.1 p'.1.1
  marks : m.SameMarks S p.2 p'.2
  units : Installed p.1.1 p.2
  units' : Installed p'.1.1 p'.2

variable {m} {ω ω' : Hs d} {p p' : HB d J × Finset (MkB d J)}

theorem Patch.symm (h : m.Patch x t ω ω') : m.Patch (m.pl x) (m.t.real t) ω' ω := by
  constructor
  · rw [m.pl_pl,Sign.real_real,h.words,m.pair_pair]
  · intro a ha
    have ht : (tu (m.ac a) x).isSome = true := by
      simpa only [m.pl_pl] using (m.at_ac (x:=m.pl x) (a:=a)).mpr ha
    simpa only [actP,Sign.real_real,m.ac_ac] using (h.events (m.ac a) ht).symm

theorem Match.mono (h : m.Match T ω ω') (s : S ⊆ T) : m.Match S ω ω' :=
  fun x t a b c e k => h x t a b c e (s k)

theorem Match.symm (h : m.Match S ω ω') : m.Match (S.image m.rc) ω' ω := by
  intro x t a b c e k
  obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp k
  have hx : cellR (m.pl x,m.t.real t) ∈ S := by rw [← m.rc_cellR,← hz',m.rc_rc]; exact hz
  simpa only [m.pl_pl,Sign.real_real] using (h (m.pl x) (m.t.real t) c e (by simpa using a) (by simpa using b) hx).symm

theorem HR.mono (h : m.HR T p p') (s : S ⊆ T) : m.HR S p p' :=
  ⟨h.hist.mono s,h.marks.mono s,h.units,h.units'⟩

theorem HR.symm (h : m.HR S p p') : m.HR (S.image m.rc) p' p :=
  ⟨h.hist.symm,h.marks.symm,h.units',h.units⟩

theorem Patch.same (h : m.Patch x t ω ω') (r : m.t.rev = false) :
    vm ω' (m.pl x) (m.t.real t) = vm ω x t ∧ vl ω' (m.pl x) (m.t.real t) = vl ω x t := by
  simpa only [ends,pair,r,Bool.false_eq_true,if_false,Prod.mk.injEq] using h.words

theorem Patch.exchange (h : m.Patch x t ω ω') (r : m.t.rev = true) :
    vm ω' (m.pl x) (m.t.real t) = vl ω x t ∧ vl ω' (m.pl x) (m.t.real t) = vm ω x t := by
  simpa only [ends,pair,r,if_true,Prod.mk.injEq] using h.words

theorem Patch.input {ν ν' : HB d J} (h : m.Patch x t ν.1 ν'.1)
    (r : m.t.rev = true) (hd : 2 ≤ d) (ha : (t,a) ∈ acs ν.1)
    {u : Pl d × Letter × Letter} (hu : u ∈ uo a) (e : u.1 = x) :
    vm ν.1 x t = u.2.1 := by
  subst x
  have hv := (h.events a (at_iff.mpr ⟨u,hu,rfl⟩)).mp ha
  rw [← (h.exchange r).2]
  have he := act_letter hd (ω:=ν') (t:=m.t.real t) (a:=m.ac a) hv (m.mem_uo.mpr hu)
  simpa only [unit,pair,r,if_true] using he

end Motion
end FH.P84S
#print axioms FH.P84S.Motion.Patch.symm
#print axioms FH.P84S.Motion.HR.mono
#print axioms FH.P84S.Motion.HR.symm
#print axioms FH.P84S.Motion.Patch.input
