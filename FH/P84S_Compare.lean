/-
Assemble the local isomorphism. After the metric, trial, marker and
witness arguments, two statements about a single interior cube and
the primitive family remain. No stages or prefix comparisons occur
in these local inputs.
-/
import FH.P84S_Trials
open FH.PA FH.PB FH.R6 FH.C MeasureTheory
noncomputable section
namespace FH.P84S

abbrev Input (n : ℕ) [NeZero n] := HB n n × Finset (MkB n n)
abbrev ext {n : ℕ} [NeZero n] (Q : Box) (p : Input n) := extC Q p.1.1 p.2
abbrev admitted {n : ℕ} [NeZero n] (P : Params) (Q : Box) (p : Input n) :=
  Admitted P (FHG.Hof 0) Q (rcB Q (ext Q p))

namespace Motion
variable {n : ℕ} [NeZero n] {m : Motion} {P : Params}
    {ρ₀ ρ : ℝ} {Q Q' : Box}

structure Cubes (m : Motion) (n : ℕ) [NeZero n] (P : Params) : Prop where
  walls : ∀ Q Q' (p p' : Input n), m.CR n Q Q' → m.HR (cls' Q) p p' →
    (admitted P Q p ↔ admitted P Q' p')
  paths : ∀ Q Q' X (p p' : Input n) G G', m.CR n Q Q' →
    cls' Q ⊆ X → X ⊆ m.frame n → m.HR X p p' → m.Marks G G' →
    (∀ z ∈ G, 0 < dep Q z.cell) → ∀ (f f' : HB n n → ℂ),
    (∀ ω ω', m.HR X (ω,G) (ω',G') → f ω = f' ω') →
    ∫ ω, f ω ∂kerC P 0 Q G (ext Q p) = ∫ ω, f' ω ∂kerC P 0 Q' G' (ext Q' p')

theorem Cubes.adm (u : m.Cubes n P) {p p' : Input n} (c : m.CR n Q Q')
    (h : m.HR (cls' Q) p p') : adC P 0 Q (ext Q p) ↔ adC P 0 Q' (ext Q' p') := by
  have a := u.walls _ _ _ _ c h
  have e : plB Q (ext Q p) ↔ plB Q' (ext Q' p') := by
    rw [c.box]
    exact m.plain Q p.1.1 p'.1.1 h.marks
  exact and_congr ⟨fun _ => Rok_ext _ _ _,fun _ => Rok_ext _ _ _⟩ (and_congr e a)

lemma cell_image (m : Motion) (X : Finset (RC n n)) :
    @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) m.rc X = X.image m.rc :=
  congrArg (fun i => @Finset.image _ _ i m.rc X) (Subsingleton.elim _ _)

def comparison (u : m.Cubes n P) (law : m.Lawful)
    (h₁ : 3000 ≤ ρ₀) (h₂ : 200*ρ ≤ n) :
    Fixed.LocI (pmC n n P true) (pmC n n P true) 0 ρ₀ ρ where
  W := m.frame n
  W' := m.frame n
  φ := m.rc
  inj := m.inj_rc.injOn
  img := (m.cell_image _).trans m.frame_image
  AR := m.AR n
  HR := m.HR
  MR := m.Marks
  CR q q' := m.CR n q.1 q'.1
  HRm _ _ _ _ s h := h.mono s
  has X _ p _ h := h.marks.has.trans (iff_of_eq (congrArg (fun S => hit S p.2) (m.cell_image X).symm))
  B1 a _ r h _ := by rw [h.1]; exact (m.ball (n:=n) a r).trans (m.cell_image _).symm
  B2 a _ r h k := by
    rw [h.1] at k
    exact m.ball_back (W:=m.frame n) (a:=a) (ρ:=r) (by rw [m.frame_image]; exact k)
  bary X s h := by
    have e := m.bary s h
    rw [← m.cell_image X] at e
    exact e
  M0 := Marks.empty _
  Mu _ _ _ _ g h := g.union h
  cc _ _ c := ⟨c.sub,c.cc.trans (m.cell_image _).symm⟩
  nT _ _ _ := rfl
  tr _ _ _ h lo hi s k := trials P k law h (h₁.trans lo) (by linarith) s
  adm _ _ _ _ c h := u.adm c h
  wi q q' p p' y _ _ := (wi_at_zero (P:=P) q p.1 y).trans (wi_at_zero (P:=P) q' p'.1 y).symm
  ker q q' := u.paths q.1 q'.1

end Motion

variable {n : ℕ} [NeZero n] {P : Params} {ρ₀ ρ : ℝ} {X : Finset Cell}

theorem Dir.bridge (r : Dir) (s : Scale n X ρ₀ ρ) (h : 3000 ≤ ρ₀)
    (u : (r.centred n n X).Cubes n P) (F₀ : Fam (pmC n n P true) 0)
    (init : ∃ rel, Attached.FR (Motion.comparison u (r.centred_lawful n n X) h s.high)
      F₀ F₀ rel) : Attached.Bridge r n X ρ₀ ρ F₀ := by
  obtain ⟨rel,v⟩ := init
  refine ⟨_,rel,v,rfl,fun S e => s.covers r e,?_,?_⟩
  · intro S e
    have f := (s.image r).covers r e
    rw [r.centred_symm] at f
    exact f
  · intro h mk hs ω ω' hw hv S e
    have hn : 16 ≤ n := by have := s.size; omega
    exact r.chosen_fibre hn hn hs mk s.fits (s.image r).fits hw hv e

end FH.P84S
#print axioms FH.P84S.Motion.Cubes.adm
#print axioms FH.P84S.Motion.comparison
#print axioms FH.P84S.Dir.bridge
