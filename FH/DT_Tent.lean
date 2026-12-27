/-
A local stretching of ordered timestamps. A small inside interval is expanded into the first quarter, the next into the second quarter, and the rest into the last half.
-/
import FH.DT_Product
import FH.DT_Invar
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter

structure Width (s r R : ℝ) : Prop where
  pos : 0 < s
  sr : s < r
  rR : r < R
  unit : R ≤ 1

def deflect (s r R : ℝ) := join 0 id (join s (fun t => 0 + (R/(4*s))*t)
    (join r (fun t => R/4 + (R/(4*r))*t) (join R (fun t => R/2 + (1/2)*t) id)))
def slope (s r R : ℝ) := join 0 (fun _ => 1) (join s (fun _ => R/(4*s))
    (join r (fun _ => R/(4*r)) (join R (fun _ => 1/2) (fun _ => 1))))

def coord (rev : Bool) (a t : ℝ) := if rev then a - t else t - a
def stretch (rev : Bool) (a s r R t : ℝ) :=
  if rev then a - deflect s r R (a - t) else a + deflect s r R (t - a)
def jac (rev : Bool) (a s r R t : ℝ) := slope s r R (coord rev a t)
def Fits (m : ℕ) (rev : Bool) (a : ℝ) : Prop :=
  if rev then 1 ≤ a ∧ a ≤ m else 0 ≤ a ∧ a + 1 ≤ m

def box (rev : Bool) (a r : ℝ) {n : ℕ} (ts : Fin n → ℝ) :=
  Finset.univ.filter fun i => coord rev a (ts i) ∈ Set.Ico 0 r

variable {s r R a : ℝ} {m n : ℕ} {rev : Bool}

theorem mem_box {ts : Fin n → ℝ} {i : Fin n} :
    i ∈ box rev a r ts ↔ coord rev a (ts i) ∈ Set.Ico 0 r := by simp [box]

theorem Width.valid (h : Width s r R) : OK (deflect s r R) (slope s r R) := by
  obtain ⟨s0,sr,rR,_⟩ := h
  have r0 := s0.trans sr
  have R0 := r0.trans rR
  have a := OK.join R R (OK.lin (R/2) (show (0:ℝ) < 1/2 by norm_num)) OK.id
    (fun t ht => by linarith) (fun t ht => ht)
  have b := OK.join r (R/2) (OK.lin (R/4) (show (0:ℝ) < R/(4*r) by positivity)) a
    (fun t ht => by
      have hh := mul_lt_mul_of_pos_left ht (by positivity : (0:ℝ) < R/(4*r))
      rw [show R/(4*r)*r = R/4 by field_simp] at hh
      linarith)
    (fun t ht => by
      refine le_trans ?_ (a.mono.monotone ht)
      rw [join,if_pos rR]
      linarith)
  have c := OK.join s (R/4) (OK.lin 0 (show (0:ℝ) < R/(4*s) by positivity)) b
    (fun t ht => by
      rw [zero_add]
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left ht (by positivity)) ?_
      field_simp)
    (fun t ht => by
      refine le_trans ?_ (b.mono.monotone ht)
      rw [join,if_pos sr]; exact le_add_of_nonneg_right (by positivity))
  exact OK.join 0 0 OK.id c (fun t ht => ht) fun t ht => by
    refine le_trans ?_ (c.mono.monotone ht)
    simp [join,s0]

theorem Width.ok (h : Width s r R) (rev : Bool) (a : ℝ) :
    OK (stretch rev a s r R) (jac rev a s r R) := by
  cases rev
  · exact h.valid.up a
  · exact h.valid.down a

theorem Width.fixed (h : Width s r R) {t : ℝ} (u : t ≤ 0 ∨ R ≤ t) :
    deflect s r R t = t := by
  obtain ⟨s0,sr,rR,_⟩ := h
  rcases u with l|l
  · rcases lt_or_eq_of_le l with u|rfl
    · rw [deflect,join,if_pos u]; rfl
    · simp [deflect,join,s0]
  · have r0 := s0.trans sr
    simp only [deflect,join,if_neg (s0.trans_le (sr.le.trans (rR.le.trans l))).not_gt,
      if_neg (sr.trans_le (rR.le.trans l)).not_gt,if_neg (rR.trans_le l).not_gt,
      if_neg l.not_gt,id_eq]

theorem Width.endpoints (h : Width s r R) (fit : Fits m rev a) :
    stretch rev a s r R 0 = 0 ∧ stretch rev a s r R m = m := by
  have u := h.unit
  cases rev <;> simp only [stretch,Fits,if_true,Bool.false_eq_true,if_false] at fit ⊢
  · rw [h.fixed (show 0 - a ≤ 0 ∨ R ≤ 0 - a from Or.inl (by linarith [fit.1])),
      h.fixed (show (m:ℝ) - a ≤ 0 ∨ R ≤ m - a from Or.inr (by linarith [fit.2]))]
    constructor <;> ring
  · rw [h.fixed (show a - 0 ≤ 0 ∨ R ≤ a - 0 from Or.inr (by linarith [fit.1])),
      h.fixed (show a - m ≤ 0 ∨ R ≤ a - m from Or.inl (by linarith [fit.2]))]
    constructor <;> ring

theorem Width.delta (h : Width s r R) (t : ℝ) : |deflect s r R t - t| ≤ 1 := by
  by_cases e : t ≤ 0 ∨ R ≤ t
  · rw [h.fixed e,sub_self,abs_zero]; norm_num
  push_neg at e
  have u := h.valid.mono e.1
  have v := h.valid.mono e.2
  rw [h.fixed (Or.inl le_rfl)] at u
  rw [h.fixed (Or.inr le_rfl)] at v
  rw [abs_le]; constructor <;> linarith [h.unit,e.1,e.2]

theorem Width.retime (h : Width s r R) (fit : Fits m rev a)
    {ts : Fin n → ℝ} (ht : StrictMono ts) (rng : ∀ i, 0 < ts i ∧ ts i < m) :
    Retime m ts (stretch rev a s r R ∘ ts) (box rev a R ts) := by
  obtain ⟨lo,hi⟩ := h.endpoints fit
  have v := (h.ok rev a).mono
  refine ⟨v.comp ht,fun i => ⟨lo ▸ v (rng i).1,hi ▸ v (rng i).2⟩,?_,?_⟩
  · intro i
    have g := h.delta (coord rev a (ts i))
    cases rev <;> simp only [Function.comp_apply,stretch,coord,if_true,Bool.false_eq_true,if_false,abs_le] at g ⊢ <;>
      constructor <;> linarith [g.1,g.2]
  · intro i hi
    rw [mem_box,Set.mem_Ico] at hi
    have f := h.fixed (t := coord rev a (ts i)) (by by_cases p : 0 ≤ coord rev a (ts i)
                                                    · exact Or.inr (le_of_not_gt (fun q => hi ⟨p,q⟩))
                                                    · exact Or.inl (le_of_not_ge p))
    cases rev <;> simp only [Function.comp_apply,stretch,coord,if_true,Bool.false_eq_true,if_false] at f ⊢ <;>
      rw [f] <;> ring

end Alter
end FH.DT
#print axioms FH.DT.Alter.Width.retime
