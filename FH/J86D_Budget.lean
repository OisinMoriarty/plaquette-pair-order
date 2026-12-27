/-
Both field bounds with one pre-cutoff constant. The coefficient and
third-derivative identities are on the same point and probability law.
-/
import FH.J86D_Join
open MeasureTheory FH.HI FH.HR FH.J86
noncomputable section
namespace FH.J86D.Join

def Costs.field (c : Costs) (C : ℝ) : ℝ :=
  J86S.supC c.clock c.sample c.shifts c.density C c.osc

def Costs.event (c : Costs) (C F : ℝ) : ℝ :=
  J86S.eventC c.linked F c.clock c.sample c.shifts c.density C c.osc c.current c.count

/-- Bound for the entire correction, including H18, the two H19
quantities and the eleven joining terms. It does not use the microscopic
matrix constant, any error at the point, or the cutoff. -/
def Costs.total (c : Costs) (C F : ℝ) : ℝ :=
  max (max 1 c.osc) (max (c.join C F) (max (c.field C) (c.event C F)))

theorem Costs.one (c : Costs) (C F : ℝ) : 1 ≤ c.total C F :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem Costs.osc_le (c : Costs) (C F : ℝ) : c.osc ≤ c.total C F :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem Costs.join_le (c : Costs) (C F : ℝ) : c.join C F ≤ c.total C F :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem Costs.field_le (c : Costs) (C F : ℝ) : c.field C ≤ c.total C F :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Costs.event_le (c : Costs) (C F : ℝ) : c.event C F ≤ c.total C F :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Costs.pos (c : Costs) (C F : ℝ) : 0 < c.total C F :=
  zero_lt_one.trans_le (c.one C F)

theorem Costs.small {c : Costs} {C F δ : ℝ} (hd : 0 ≤ δ)
    (h : c.total C F ^ 2 * δ ≤ 1) : δ ≤ 1 ∧ c.total C F * δ ≤ 1 := by
  have hs := c.one C F
  have h1 : c.total C F * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show c.total C F ≤ c.total C F ^ 2 by nlinarith) hd).trans h
  exact ⟨(le_mul_of_one_le_left hd hs).trans h1,h1⟩

variable {α ι : Type*} [Countable α] {p : Pt} {D : Local} {Q : HR.Path p.L}
    {B : Book p.L Q.J α} {U : E.Shifts Q.J}
    {ev : J86S.Events Q ι} {f : Link p.L → HI.Site p.L → ℝ} {d : Link p.L → ℝ}
    {C F δ M R : ℝ} {c : Costs}

/-- The additional inputs at the second and third probes. M is the
microscopic matrix constant and R bounds the third-probe error per
Nβ. They are kept separate from the H18 and sampling constants.
Only the indicated upper sides of the residual identities are used. -/
structure Moments (D : Local) (p : Pt) (Q : HR.Path p.L) (B : Book p.L Q.J α)
    (U : E.Shifts Q.J) (ev : J86S.Events Q ι) (f : Link p.L → HI.Site p.L → ℝ)
    (d : Link p.L → ℝ) (c : Costs) (M R : ℝ) : Prop where
  nonneg : 0 ≤ ∑ i, J86S.exactMoment D p f d i
  residual : 0 ≤ R
  density : ∃ s : J86S.DensityMoment Q f d (J86S.exactMoment D p f d) c.sample,
    s.Admitted B c.density U
  third : ∃ (Y : J86S.Third Q α) (r : J86S.Rates Q α) (exact3 η : ℝ),
    Y.Valid (.series inferInstance) B B f c.density c.current U ∧
    r.Valid B f d c.linked ∧
    ev.A f d + r.one B (.series inferInstance) + r.two B (.series inferInstance) f +
      Y.mean (.series inferInstance) + r.four B (.series inferInstance) f - exact3 ≤ η ∧
    exact3 ≤ M * MM D p f d ∧ η ≤ R * (Nn p.L * p.β)

theorem Moments.mm (h : Moments D p Q B U ev f d c M R) (hb : 0 ≤ p.β) :
    0 ≤ MM D p f d :=
  add_nonneg (mul_nonneg (show 0 ≤ Nn p.L by unfold Nn; positivity) hb)
    (mul_nonneg hb h.nonneg)

/-- The g obtained here supplies both the field square budget and
the simultaneous majorants required for the connected terms. -/
theorem Moments.budget (h : Moments D p Q B U ev f d c M R)
    (a : Core Q B U f d c δ p.β) (k : Kernel f C F) :
    ∃ g, J86S.Control Q f d g ∧ J86S.budget Q g ≤ c.total C F * MM D p f d ∧
      ev.A f d ≤ (M + R + c.total C F * δ) * MM D p f d := by
  obtain ⟨s,hs⟩ := h.density
  obtain ⟨Y,r,x,η,hy,hr,he,hx,hη⟩ := h.third
  obtain ⟨g,hg,hb,ha⟩ := s.both (a.data k) a.counts hs a.card a.h18 h.nonneg
    hy (a.h8.mono (by norm_num)) a.card c.current_nn hr (.series inferInstance)
    (a.h8.mono (by norm_num)) a.left c.linked_nn k.sup k.point c.clock_nn a.size
    a.beta a.unit c.osc_nn c.sample_nn he hx h.residual hη
  have hm := h.mm a.beta
  exact ⟨g,hg,hb.trans (mul_le_mul_of_nonneg_right (c.field_le C F) hm),
    ha.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (c.event_le C F) a.small)) hm)⟩

end FH.J86D.Join

#print axioms FH.J86D.Join.Costs.one
#print axioms FH.J86D.Join.Costs.osc_le
#print axioms FH.J86D.Join.Costs.join_le
#print axioms FH.J86D.Join.Costs.field_le
#print axioms FH.J86D.Join.Costs.event_le
#print axioms FH.J86D.Join.Costs.pos
#print axioms FH.J86D.Join.Costs.small
#print axioms FH.J86D.Join.Moments.mm
#print axioms FH.J86D.Join.Moments.budget
