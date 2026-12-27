/-
Complete C.12(b) by sending old flags to the ordinary variables and using trial-depth only almost everywhere.
-/
import FH.CY_TProducts
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
variable {M : PM} {y : Fld} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {R c₀ ε : ℝ} {W n j : ℕ} {Q : M.Cb} {q : Tr M n}
variable {D : Drift M y}

theorem DrStage.step (h : DrStage D U F) (s : DrSide F R W) (j : ℕ) (c₀ ε' : ℝ) :
    DrStage D (U.add (Vpot U F R W j)) (newFam U F R W j c₀ ε') := by
  refine ⟨?_,?_⟩
  · rintro (a | a) ω G
    · exact h.free a ω G
    exact h.pot s j a ω G
  rintro (c | a | ⟨k,a⟩)
  · exact h.cluster s c₀ c
  · exact h.lab a.1
  have hs : (F.lab a.1).S ⊆ M.B (F.lab a.1).anchor (32*R) := by
    have := s.sub a.1
    rwa [tS,if_pos a.2] at this
  show DrLabel D (ite _ _ _ : Label M 0)
  unfold DrLabel
  by_cases k0 : k = 0
  · rw [if_pos k0]
    filter_upwards [(h.lab a.1).flags] with θ e
    intro Q d g ω G w
    show (F.lab a.1).f ω G θ.1 θ.2 y * _ = _ * ((F.lab a.1).f ω G θ.1 θ.2 0 * _)
    rw [e Q (fun x hx => d x (hs hx)) g,mul_assoc]
    rfl
  rw [if_neg k0]
  by_cases k1 : k = 1
  · rw [if_pos k1]
    filter_upwards [(h.lab a.1).products (M.trLaw (F.lab a.1).anchor R (M.nT 0 R))] with θ e
    intro Q d g ω G w
    show (F.lab a.1).f ω G θ.1 w y * _ = _ * ((F.lab a.1).f ω G θ.1 w 0 * _)
    rw [e Q (fun x hx => d x (hs hx)) g,mul_assoc]
    simp only [h.res s j]
    rfl
  · rw [if_neg k1]
    filter_upwards [s.trial a.1 a.2] with q d
    intro Q _ _ ω G w
    show excl _ R ω G _ = (∏ z ∈ (∅ : ML M), D.lift Q z) * excl _ R ω G _
    rw [Finset.prod_empty,one_mul]
    simp only [h.res s j,fun i => (h.lab a.1).slot (s.props a.1) h.free q i (d i)]

theorem DrStage.path (c : Cst) (R₀ : ℝ) (F₀ : Fam M 0)
    (base : DrStage D (Pot.zero M) F₀) :
    ∀ k, (∀ j < k, DrSide (stage c R₀ F₀ j).2 (c.Rj R₀ j) (2^j)) →
      DrStage D (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2
  | 0, _ => base
  | k+1, h => (DrStage.path c R₀ F₀ base k
      fun j hj => h j (by omega)).step (h k (by omega)) k _ _

#print axioms DrStage.path
end FH.CY
