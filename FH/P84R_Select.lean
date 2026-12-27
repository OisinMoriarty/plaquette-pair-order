/-
Successful placements can vary over an uncountable family of graphs.
A factor-two slack suffices to keep at most one successful exit in the
finite branch of FHGR.States, even if the supremum is never attained.
-/
import FH.P84R_Exits
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open Classical

variable {α : Type} {A : α → ℝ≥0∞} {f : α → ℕ} {r : α → α → Prop}
    {a b : α} {L : ℝ}

def budget (A : α → ℝ≥0∞) (f : α → ℕ) (r : α → α → Prop) (a : α) :=
  ⨆ x, ⨆ (_ : r x a ∧ f x = f a), A x

theorem budget_ge (A : α → ℝ≥0∞) (h : r b a) (g : f b = f a) :
    A b ≤ budget A f r a :=
  le_iSup₂_of_le b ⟨h,g⟩ le_rfl

theorem select_exit (fin : ∀ y, A y ≠ ⊤)
    (step : A a ≤ (1/8)*budget A f r a + expW L*A b) :
    ∃ (ex : Finset α) (w : α → ℝ), (∀ x ∈ ex, r x a ∧ 0 ≤ w x ∧ f x = f a) ∧
      ∑ x ∈ ex, w x ≤ 1/4 ∧ (A a).toReal ≤
        ∑ x ∈ ex, w x * (A x).toReal + Real.exp L*(A b).toReal := by
  let B := Real.exp L*(A b).toReal
  rcases le_or_gt (A a).toReal B with h|h
  · exact ⟨∅,fun _ => 0,by simp,by simp,by simpa using h⟩
  have ex : ∃ x, r x a ∧ f x = f a ∧ (A a).toReal ≤ 1/4*(A x).toReal+B := by
    by_contra! neg
    let C := 4*((A a).toReal-B)
    have p : 0 ≤ C := by unfold C;linarith
    have sup : budget A f r a ≤ ENNReal.ofReal C := by
      refine iSup₂_le fun x hx => (ENNReal.le_ofReal_iff_toReal_le (fin x) p).mpr ?_
      have y := neg x hx.1 hx.2
      unfold C
      linarith
    have z := step.trans (add_le_add (mul_le_mul_left' sup (1/8)) le_rfl)
    have e : (1/8:ℝ≥0∞) = ENNReal.ofReal (1/8) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    have t : expW L*A b = ENNReal.ofReal B := by
      rw [expW,show B=Real.exp L*(A b).toReal by rfl,ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_toReal (fin b)]
    have n : 0 ≤ B := mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    rw [t,e,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/8),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ 1/8*C) n] at z
    have q := (ENNReal.le_ofReal_iff_toReal_le (fin a) (by positivity)).mp z
    unfold C at q
    linarith
  obtain ⟨x,xr,xf,xv⟩ := ex
  refine ⟨{x},fun _ => 1/4,?_,?_,?_⟩
  · intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨xr,by norm_num,xf⟩
  · simp
  simpa using xv

structure Target where
  Fu : ℕ → ℝ
  Z : ℝ≥0∞
  p : ℝ
  T : ℝ
  s2 : ℝ
  C : ℝ
  c0 : ℝ
  L : ℕ
  J : ℕ

namespace Target
def terminal (p : Target) (n : ℕ) (W : ℝ≥0∞) : Prop :=
  ∃ (us : List ℕ) (Jm : ℕ), us.length ≤ 4*n ∧ (∀ u ∈ us, 1 ≤ u) ∧ us.sum+Jm=p.J ∧
    Jm ≤ 4*n*p.L ∧ W ≤ expW ((us.map p.Fu).sum + p.p*p.L^2*Jm +
      p.C*n*p.s2 - p.c0*n*p.T)

def states (p : Target) (W : ℝ≥0∞) :=
  FHGR.States p.Fu p.Z.toReal p.p p.L p.T p.s2 p.C p.c0 p.L p.J W

theorem certify {p : Target} (zf : p.Z ≠ ⊤) (fin : ∀ y, A y ≠ ⊤)
    (wf : WellFounded r) (z : f a = 0)
    (h : ∀ y, (f y = 0 ∧ A y ≤ p.Z) ∨ (1 ≤ f y ∧ p.terminal (f y) (A y)) ∨
      ∃ b, r b y ∧ f b = f y + 1 ∧
        A y ≤ (1/8)*budget A f r y + expW p.L*A b) :
    Nonempty (p.states (A a)) := by
  refine ⟨⟨α,fun y => (A y).toReal,f,r,wf,a,
    ⟨z,(ENNReal.ofReal_toReal (fin a)).symm.le⟩,fun y => ?_⟩⟩
  rcases h y with ⟨g,j⟩|⟨g,u,m,a₁,a₂,a₃,a₄,a₅⟩|⟨b,hb,fb,j⟩
  · exact Or.inl ⟨g,ENNReal.toReal_mono zf j⟩
  · exact Or.inr (Or.inl ⟨g,u,m,a₁,a₂,a₃,a₄,
      (ENNReal.le_ofReal_iff_toReal_le (fin y) (Real.exp_pos _).le).mp a₅⟩)
  obtain ⟨s,w,i,k,d⟩ := select_exit fin j
  exact Or.inr (Or.inr ⟨s,w,b,i,k,hb,fb,d⟩)
end Target
#print axioms select_exit
#print axioms Target.certify
end FH.P84R
