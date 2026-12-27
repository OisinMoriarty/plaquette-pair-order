/-
FH.W13_Coord. Coefficientwise measurability is closed under all jet operations of the expansion.
-/
import FH.W13_Family
open MeasureTheory
noncomputable section
namespace FH.W13.Jet
open Classical
open FH.C86Z (intJ sumJ expJ invJ ratioJ)

variable {α : Type} [Fintype α] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {F G : Ω → Jet α}

theorem Coord.const (A : Jet α) : Coord fun _ : Ω => A := fun _ => measurable_const
theorem Coord.comp {F : Ω → Jet α} (h : Coord F) {m : Ω' → Ω} (hm : Measurable m) : Coord fun x => F (m x) :=
  fun u => (h u).comp hm
theorem Coord.add (h : Coord F) (h' : Coord G) : Coord fun x => F x + G x := fun u => (h u).add (h' u)
theorem Coord.neg (h : Coord F) : Coord fun x => - F x := fun u => (h u).neg
theorem Coord.sub (h : Coord F) (h' : Coord G) : Coord fun x => F x - G x := fun u => (h u).sub (h' u)
theorem Coord.mul (h : Coord F) (h' : Coord G) : Coord fun x => F x * G x := fun w => by
  simp only [prod_cf]
  refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
  split_ifs
  · exact (h u).mul (h' v)
  · exact measurable_const
theorem Coord.base {z : Ω → ℂ} (h : Measurable z) : Coord fun x => (Jet.base (z x) : Jet α) := fun u => by
  simp only [base_cf]
  split_ifs
  · exact h
  · exact measurable_const
theorem Coord.zeroProbe (h : Coord F) : Measurable fun x => Jet.zeroProbe (F x) := h _
theorem Coord.pow (h : Coord F) (n : ℕ) : Coord fun x => F x ^ n := by
  induction n with
  | zero => simpa using Coord.const (Ω := Ω) (1 : Jet α)
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem Coord.sum {ι : Type*} (s : Finset ι) {F : ι → Ω → Jet α} (h : ∀ i ∈ s, Coord (F i)) :
    Coord fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Coord.const (Ω := Ω) (0 : Jet α)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Coord.prod {ι : Type*} (s : Finset ι) {F : ι → Ω → Jet α} (h : ∀ i ∈ s, Coord (F i)) :
    Coord fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simpa using Coord.const (Ω := Ω) (1 : Jet α)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Coord.exp (h : Coord F) : Coord fun x => FH.C86Z.expJ (F x) := by
  unfold FH.C86Z.expJ FH.C86Z.e4 FH.C86Z.tailJ
  exact (Coord.base (Complex.measurable_exp.comp h.zeroProbe)).mul
    (Coord.sum _ fun n _ => (Coord.const _).mul ((h.sub (Coord.base h.zeroProbe)).pow n))
theorem Coord.inv (h : Coord F) : Coord fun x => invJ (F x) := by
  unfold invJ FH.C86Z.defect FH.C86Z.tailJ
  have hi := Coord.base (α := α) h.zeroProbe.inv
  exact hi.mul (Coord.sum _ fun n _ => ((hi.mul (h.sub (Coord.base h.zeroProbe))).neg).pow n)
theorem Coord.ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x}) (h : Coord F) (h' : Coord G) :
    Coord fun x => if p x then F x else G x := fun u => by
  have e : (fun x => (if p x then F x else G x) u) = fun x => if p x then F x u else G x u := by
    funext x; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hp (h u) (h' u)
theorem Coord.ratio {p : Ω → Prop} (hp : MeasurableSet {x | p x}) (h : Coord F) (h' : Coord G) :
    Coord fun x => ratioJ (p x) (F x) (G x) := by
  unfold ratioJ
  exact Coord.ite hp (h.mul h'.inv) (Coord.const 0)
theorem Coord.tsum {ι : Type*} [Countable ι] {F : ι → Ω → Jet α} (h : ∀ i, Coord (F i)) :
    Coord fun x => sumJ fun i => F i x := fun u => FH.R6.meas_tsum fun i => h i u
theorem Coord.int {κ : Ω → Measure Ω'} (hk : Measurable κ) (hf : ∀ a, IsFiniteMeasure (κ a))
    {F : Ω → Ω' → Jet α} (h : Coord fun p : Ω × Ω' => F p.1 p.2) : Coord fun a => intJ (κ a) (F a) :=
  fun u => FH.R5.meas_int hk hf (f := fun a b => F a b u) (h u)

#print axioms Coord.ratio
#print axioms Coord.tsum
#print axioms Coord.int
end FH.W13.Jet
