/-
Only the radii enter the generated coefficients. The estimates and
penalties assigned to the labels can be changed independently.
-/
import FH.Price_Book
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Price
open Classical FH.RiskH.Audit
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}

theorem same_step (h : FamEq F H) (U : Pot M) (R : ℝ) (W j : ℕ) :
    Vpot U F R W j = Vpot U H R W j := by
  obtain ⟨p,rfl⟩ := h
  rfl

theorem same_partition (h : FamEq F H) (U : Pot M) (y : Fld) :
    Zrep U F y = Zrep U H y := by
  obtain ⟨p,rfl⟩ := h
  rfl

theorem transport (h : FamEq F H) (U : Pot M) (R : ℝ)
    (W j : ℕ) (c d δ γ : ℝ) :
    FamEq (newFam U F R W j c δ) (newFam U H R W j d γ) := by
  obtain ⟨p,rfl⟩ := h
  rw [present,present,same_admission]
  unfold fresh
  apply labels
  rintro (a|a|⟨k,a⟩)
  · exact group_eq p U R W c d _
  · exact ⟨p a.1,rfl⟩
  · dsimp only
    split_ifs <;> exact ⟨_,rfl⟩

theorem iterate (F : Fam M g) (c d : Cst) (hr : c.ϱ = d.ϱ) (R₀ : ℝ) (j : ℕ) :
    (stage c R₀ F j).1 = (stage d R₀ F j).1 ∧
      FamEq (stage c R₀ F j).2 (stage d R₀ F j).2 := by
  induction j with
  | zero => exact ⟨rfl,fun_id F⟩
  | succ j ih =>
    obtain ⟨hu,hf⟩ := ih
    have e : c.Rj R₀ j = d.Rj R₀ j := by unfold Cst.Rj; rw [hr]
    dsimp only [stage]
    rw [hu,e,same_step hf]
    exact ⟨rfl,transport hf _ _ _ _ _ _ _ _⟩
where
  fun_id (G : Fam M g) : FamEq G G := ⟨fun a => (G.lab a).A,rfl⟩

theorem partition (F : Fam M g) (c d : Cst) (hr : c.ϱ = d.ϱ) (R₀ : ℝ) (j : ℕ) (y : Fld) :
    Zrep (stage c R₀ F j).1 (stage c R₀ F j).2 y =
      Zrep (stage d R₀ F j).1 (stage d R₀ F j).2 y := by
  obtain ⟨hu,hf⟩ := iterate F c d hr R₀ j
  rw [hu,same_partition hf]
end FH.RiskH.Price
#print axioms FH.RiskH.Price.iterate
#print axioms FH.RiskH.Price.partition
