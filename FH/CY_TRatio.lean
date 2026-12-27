/-
Cancel the common nonzero exterior factor. Neutrality is required only on the inner kernel.
-/
import FH.CY_TDrift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
variable {M : PM} {y : Fld} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {R c₀ ε : ℝ} {W n j : ℕ} {Q : M.Cb} {q : Tr M n}
variable {D : Drift M y}

theorem DrLabel.slot (h : DrLabel D L) (p : DrProps L) (u : Free y U)
    (q : Tr M n) (i : Fin n) (d : DrDeep (q.2 i) L.S) (ω G) :
    GAi U L y q i ω G = GAi U L 0 q i ω G := by
  unfold GAi
  set e := M.ext (q.2 i) ω G
  obtain ⟨φ,hφ,k⟩ := D.eq (q.2 i) ω G
  have hd : Dint (g:=0) U y (q.2 i) e = φ * Dint (g:=0) U 0 (q.2 i) e := by
    unfold Dint
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [k ∅ (by simp [Internal])] with ω' h'
    have t := h'.2
    rw [Finset.prod_empty,mul_one] at t
    rw [t,u.on,mul_assoc]
  have hn : Nint U L y q i e = φ * Nint U L 0 q i e := by
    unfold Nint
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.flags] with θ hθ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [k (L.marks θ.1) (fun z hz => d _ (p.inside θ.1 z hz))] with ω' h'
    rw [hθ (q.2 i) d h'.1,u.on]
    linear_combination (Complex.exp (U.on (M.cells (q.2 i)) 0 ω' (L.marks θ.1)) *
      L.f ω' (L.marks θ.1) θ.1 θ.2 0 *
      ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I 0 (q.2 l) ω' (L.marks θ.1) : ℝ) : ℂ)) * h'.2
  simp only [hd,hn,mul_div_mul_left _ _ hφ]

theorem DrLabel.ga (h : DrLabel D L) (p : DrProps L) (u : Free y U)
    (t : DrTrial R L) (ω G) : GA U L R y ω G = GA U L R 0 ω G := by
  unfold GA
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [t] with q hq
  exact Finset.sum_congr rfl fun i _ => h.slot p u q i (hq i) ω G

theorem DrStage.pot (h : DrStage D U F) (s : DrSide F R W) (j : ℕ) :
    Free y (Vpot U F R W j) :=
  fun a ω G => (h.lab a.1).ga (s.props a.1) h.free (s.trial a.1 a.2) ω G

theorem DrStage.res (h : DrStage D U F) (s : DrSide F R W) (j : ℕ) (Q ω G) :
    resF U F R W j Q y ω G = resF U F R W j Q 0 ω G := by
  unfold resF
  rw [(h.pot s j).on]

#print axioms DrStage.res
end FH.CY
