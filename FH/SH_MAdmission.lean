/-
  All seven admission tests are local in the two end words.
-/
import FH.SH_MExterior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {Q : Box} {u u' v v' : Word}

def same (Q : Box) (u v : Word) := ∀ x ∈ Q.sites, u x = v x

theorem same.count (hu : same Q u u') :
    FH.count Q.sites u = FH.count Q.sites u' :=
  Finset.sum_congr rfl fun x hx => congrArg Letter.n (hu x hx)

theorem same.parity (hu : same Q u u') :
    FH.parity Q.sites u = FH.parity Q.sites u' :=
  Finset.sum_congr rfl fun x hx => congrArg Letter.par (hu x hx)

theorem same.np (hu : same Q u u') (T : Tile) : NP Q u T = NP Q u' T := by
  classical
  have h : T.sites Q ⊆ Q.sites := Finset.filter_subset _ _
  exact Finset.sum_congr rfl fun x hx => congrArg Letter.n (hu x (h hx))

theorem same.mob (hu : same Q u u') (T : Tile) :
    Mobile (T.sites Q) u ↔ Mobile (T.sites Q) u' := by
  classical
  have h : T.sites Q ⊆ Q.sites := Finset.filter_subset _ _
  unfold Mobile
  refine or_congr (exists_congr fun x => and_congr_right fun hx => ?_)
    (exists_congr fun x => and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy => ?_)
  · rw [hu _ (h hx)]
  · rw [hu _ (h hx),hu _ (h hy)]

theorem admit_iff (P : Params) (H : ℝ≥0∞) (hu : same Q u u') (hv : same Q v v')
    (a : List Action) :
    Admitted P H Q ⟨u,v,a⟩ ↔ Admitted P H Q ⟨u',v',a⟩ := by
  classical
  have ef : ∀ T, flux P Q ⟨u,v,a⟩ T = flux P Q ⟨u',v',a⟩ T := by
    intro T
    unfold flux
    cases T.f <;> simp only [hu.np,hv.np] <;> rfl
  have eb : ∀ T, Bad P (tol₀ P).h Q ⟨u,v,a⟩ T ↔ Bad P (tol₀ P).h Q ⟨u',v',a⟩ T := by
    intro T
    unfold Bad
    split_ifs <;> first | rfl | simp only [hu.np,hv.np,hu.mob,hv.mob,ef]
  have et : test1 H Q ⟨u,v,a⟩ ↔ test1 H Q ⟨u',v',a⟩ := by
    unfold test1 netParity netCount
    simp only [hu.parity,hv.parity,hu.count,hv.count]
    rfl
  have es : test5 P (tol₀ P) H Q ⟨u,v,a⟩ ↔ test5 P (tol₀ P) H Q ⟨u',v',a⟩ := by
    unfold test5
    simp only [ef]
  have ex : test6 P (tol₀ P) H Q ⟨u,v,a⟩ ↔ test6 P (tol₀ P) H Q ⟨u',v',a⟩ := by
    unfold test6
    have e : Bad P (tol₀ P).h Q ⟨u,v,a⟩ = Bad P (tol₀ P).h Q ⟨u',v',a⟩ :=
      funext fun T => propext (eb T)
    simp only [e]
  unfold Admitted Passes
  rw [et,es,ex]
  rfl

#print axioms admit_iff
end FH.QG.SH.MF
