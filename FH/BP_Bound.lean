/-
FH.BP_Bound. Measurable majorants are enough to give a lower integral bound on admission. No measurability of an arbitrary admissible ranking rule is used.
-/
import FH.BP_Admission
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u a b : ℝ} {X Y : V3 → ℝ}

abbrev shifts (u : ℝ) := cubeS (1/8) u
abbrev mean (u : ℝ) := placeE (1/8) u

/-- Existence of a measurable nonnegative majorant of the stated mean. -/
def Bound (u a : ℝ) (X : V3 → ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : V3 → ℝ≥0∞, Measurable f ∧ mean u f ≤ er a ∧ ∀ v ∈ shifts u, er (X v) ≤ f v

theorem Bound.mono (h : Bound u a X) (e : ∀ v ∈ shifts u, Y v ≤ X v) : Bound u a Y := by
  obtain ⟨p,f,m,k,q⟩ := h
  exact ⟨p,f,m,k,fun v hv => (ENNReal.ofReal_le_ofReal (e v hv)).trans (q v hv)⟩

theorem Bound.raise (h : Bound u a X) (e : a ≤ b) : Bound u b X := by
  obtain ⟨p,f,m,k,q⟩ := h
  exact ⟨p.trans e,f,m,k.trans (ENNReal.ofReal_le_ofReal e),q⟩

theorem Bound.zero (u : ℝ) : Bound u 0 (fun _ => 0) :=
  ⟨le_rfl,fun _ => 0,measurable_const,by simp [mean,placeE],by simp⟩

theorem Bound.add (h : Bound u a X) (k : Bound u b Y) :
    Bound u (a+b) (fun v => X v + Y v) := by
  obtain ⟨p,f,m,t,q⟩ := h
  obtain ⟨p',f',m',t',q'⟩ := k
  refine ⟨add_nonneg p p',fun v => f v + f' v,m.add m',?_,fun v hv =>
    ENNReal.ofReal_add_le.trans (add_le_add (q v hv) (q' v hv))⟩
  rw [mean,placeE_add _ _ _ m,ENNReal.ofReal_add p p']
  exact add_le_add t t'

theorem Bound.smul (h : Bound u a X) {c : ℝ} (hc : 0 ≤ c) :
    Bound u (c*a) (fun v => c * X v) := by
  obtain ⟨p,f,m,k,r⟩ := h
  refine ⟨mul_nonneg hc p,fun v => er c * f v,measurable_const.mul m,?_,fun v hv => ?_⟩
  · unfold mean placeE
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_left_comm,ENNReal.ofReal_mul hc]
    exact mul_le_mul_left' k _
  · rw [ENNReal.ofReal_mul hc];exact mul_le_mul_left' (r v hv) _

theorem sum_bound {ι : Type*} (s : Finset ι) {cost : ι → V3 → ℝ} {price : ι → ℝ}
    (p : ∀ i ∈ s, Bound u (price i) (cost i)) :
    Bound u (∑ i ∈ s, price i) (fun v => ∑ i ∈ s, cost i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bound.zero u
  | @insert i s hi ih =>
    have a := p i (by simp)
    have b := ih fun j hj => p j (by simp [hj])
    simpa only [Finset.sum_insert hi] using a.add b

open Classical in
def bad (p : Prop) : ℝ := if p then 0 else 1

theorem bad_nonneg (p : Prop) : 0 ≤ bad p := by unfold bad;split <;> norm_num

def Cover (u a : ℝ) (p : V3 → Prop) := Bound u a (fun v => bad (p v))

variable {p t : V3 → Prop}

theorem Cover.weaken (h : Cover u a p) (e : ∀ v ∈ shifts u, p v → t v) : Cover u a t := by
  apply Bound.mono h
  intro v hv
  by_cases r : p v
  · simp [bad,r,e v hv r]
  unfold bad
  rw [if_neg r]
  split <;> norm_num

theorem Cover.both (h : Cover u a p) (k : Cover u b t) :
    Cover u (a+b) (fun v => p v ∧ t v) := by
  apply Bound.mono (Bound.add h k)
  intro v _
  unfold bad
  by_cases r : p v <;> by_cases s : t v <;> simp [r,s]

theorem Cover.raise (h : Cover u a p) (e : a ≤ b) : Cover u b p := Bound.raise h e

#print axioms sum_bound
#print axioms Cover.both
end FH.BP
