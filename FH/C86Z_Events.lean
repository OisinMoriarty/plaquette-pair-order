/-
H.8(a). Density exposures at arbitrary finite probe labels together with
independent affine event insertions. The constant of an event may vanish,
as for the skew coefficient of a crossed letter.
-/
import FH.C86Z_Ward

noncomputable section
namespace FH.C86Z
open Classical FH.W13

variable {T X E : Type} {ι : Type*}

/-- The auxiliary event coordinates can contain a, z and l with all
their times, bonds and additional data. -/
abbrev Coord (T X E : Type) := (T × X) ⊕ E

def density (t : T) (x : X) : Coord T X E := Sum.inl (t,x)

def exposure (f : T → X → ℂ) : Coord T X E → ℂ
  | .inl (t,x) => f t x
  | .inr _ => 0

def eventOnly (g : E → ℂ) : Coord T X E → ℂ
  | .inl _ => 0
  | .inr e => g e

variable [Fintype T] [Fintype X] [Fintype E]

omit [Fintype E] in
theorem shift_density (p : Coord T X E → ℂ) (w : T → ℂ) (t : T) (x : X) :
    translate density p w (density t x) = p (density t x) + w t := by
  simp [translate, density, ite_and]

omit [Fintype E] in
theorem shift_event (p : Coord T X E → ℂ) (w : T → ℂ) (e : E) :
    translate density p w (.inr e) = p (.inr e) := by
  simp [translate, density]

def eventJ (a : ℂ) (g : E → ℂ) (p : Coord T X E → ℂ) : Jet (Coord T X E) :=
  Jet.base (a + ∑ e, p (.inr e) * g e) + linear (eventOnly g)

theorem event_fixed (a : ℂ) (g : E → ℂ) (p : Coord T X E → ℂ) (w : T → ℂ) :
    Fixed density w (eventJ a g p) (eventJ a g (translate density p w)) := by
  rw [fixed_iff]
  refine ⟨by simp [eventJ, shift_event], ?_⟩
  intro t
  refine Cov.add (ZeroSum.base _ _) ?_
  apply zeroSum_iff.mpr
  intro i
  have h := logCov_linear (density (X := X) (E := E) t) (eventOnly g) i
  have hb : (Jet.base 0 : Jet (Coord T X E)) = 0 := map_zero Jet.scalar
  simpa [density, eventOnly, hb] using h

@[simp] theorem zero_event (a : ℂ) (g : E → ℂ) :
    Jet.zeroProbe (eventJ a g (0 : Coord T X E → ℂ)) = a := by
  simp [eventJ]

variable [Fintype ι]

/-- One conditional path: fixed prefactor, event factors and density
exposure. This formula never normalizes by the unperturbed weight. -/
def pathJ (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) (g : ι → E → ℂ)
    (p : Coord T X E → ℂ) : Jet (Coord T X E) :=
  Jet.base z * (weight (exposure f) p * ∏ i, eventJ (a i) (g i) p)

theorem path_ward (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) (g : ι → E → ℂ)
    (p : Coord T X E → ℂ) (w : T → ℂ) :
    Ward density w (fun t => ∑ x, f t x)
      (pathJ z f a g p) (pathJ z f a g (translate density p w)) := by
  have he : Fixed density w (∏ i, eventJ (a i) (g i) p)
      (∏ i, eventJ (a i) (g i) (translate density p w)) := by
    simpa only [Finset.sum_const_zero] using
      (Ward.prod (s := Finset.univ) (c := fun _ : ι => 0) fun i _ => event_fixed (a i) (g i) p w)
  exact ((ward_weight density w p (exposure f)).mul_fixed he).scale z

@[simp] theorem zero_path (z : ℂ) (f : T → X → ℂ) (a : ι → ℂ) (g : ι → E → ℂ) :
    Jet.zeroProbe (pathJ z f a g 0) = z * ∏ i, a i := by
  simp [pathJ]

@[simp] theorem path_zero (f : T → X → ℂ) (a : ι → ℂ) (g : ι → E → ℂ) (p : Coord T X E → ℂ) :
    pathJ 0 f a g p = 0 := by
  rw [pathJ, show (Jet.base 0 : Jet (Coord T X E)) = 0 from map_zero Jet.scalar, zero_mul]

#print axioms shift_density
#print axioms shift_event
#print axioms event_fixed
#print axioms zero_event
#print axioms path_ward
#print axioms zero_path
#print axioms path_zero
end FH.C86Z
