/-
Uniform upper bounds on marked children, including all thin strips.
The selected test has rho zero and is exactly the extra test in F.19.
-/
import FH.P84R_Flat
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FH.T (pull tG tX tF)
variable {w : World} {Q : Box} {lam : Record} {G : FHG.Graph}
    {s C₂ c μ₀ : ℝ} {Fl : List FHG.Flag} {e : FHG.Flag}

def stripRate (τ μ₀ : ℝ) := 2*τ*|μ₀| + 7 + 1056*τ

theorem stripRate_pos (τ μ₀ : ℝ) (t : 0 < τ) : 0 < stripRate τ μ₀ := by
  unfold stripRate
  positivity

theorem strip_bound (hS : B.Stand μ₀ {w.P with ν := 1})
    (hΦ : RiskC.Weak w.P.ε₀ w.Φ) (hl : 1 ≤ Q.len)
    (cash : ∀ i, 0 ≤ (G.edge i).charge) :
    w.cell Q lam G [] ≤ expW (stripRate w.P.τ μ₀ * Q.vol) := by
  have p : 0 ≤ ∑ i, if FHG.Full Q G i then (G.edge i).charge else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [cash]
  have a : expW (-(∑ i, if FHG.Full Q G i then (G.edge i).charge else 0)) ≤ 1 :=
    (expW_le (neg_nonpos.mpr p)).trans_eq expW_zero
  simp only [World.cell,FHG.Zw,List.map_nil,List.sum_nil,add_zero,List.prod_nil,mul_one]
  refine (mul_le_of_le_one_left' a).trans ?_
  rw [← FH.T.zG_eq]
  have h := RiskC.estimate hS (le_refl (0:ℝ)) (by simp [n3]) hΦ hl
    (tX .open_) lam (tG G) (L:=0) (fun n ts ev _ => by
      rw [neg_zero,Real.exp_zero]
      exact pow_le_one₀ le_rfl zero_le_one) (f:=fun _ => 1) (fun _ => le_rfl)
  refine h.trans (expW_le ?_)
  simp only [edgeX,Pi.zero_apply,mul_zero,add_zero,ite_self,Finset.sum_const_zero,sub_zero]
  unfold BR.cV stripRate
  exact le_of_eq (by ring)

theorem selected_test (w : World) (Q : Box) (lam : Record) (G : FHG.Graph)
    (Fl : List FHG.Flag) (z : e.rho = 0) :
    w.cell Q lam G (e::Fl) = FHG.Zw (pull w.rk) w.P 0 0 w.Φ .open_ Q lam G ⊤ Fl
      (fun fl => e.prob (pull w.rk) w.P ⊤ ⟨Q,lam,G,fl,false⟩) := by
  simp only [World.cell,FHG.Zw,List.map_cons,List.sum_cons,z,zero_mul,zero_add,
    List.prod_cons,mul_one]
  congr 2
  funext x
  exact mul_comm _ _

theorem Cubes.unpicked (h : Cubes w s C₂ c)
    (k : LocalWall w s Q lam .open_ G Fl) (u : 0 ≤ s) (y : Q.vol = s^3) :
    w.cell Q lam G Fl ≤ expW (w.P.p*s^3+plainExtra s w.P.σ C₂) := by
  refine (h.plain _ _ _ _ _ k).trans (expW_le ?_)
  rw [y,plainExtra]
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self C₂)
    (show 0 ≤ s^(2+w.P.σ) by positivity)]

theorem Cubes.picked (h : Cubes w s C₂ c)
    (k : LocalWall w s Q lam .open_ G Fl) (u : 0 ≤ s) (y : Q.vol = s^3)
    (z : e.rho = 0) (j : Chosen w.P s Q e) :
    w.cell Q lam G (e::Fl) ≤ expW (w.P.p*s^3+plainExtra s w.P.σ C₂-c*s^(3-2*w.P.γ)) := by
  rw [selected_test w Q lam G Fl z]
  refine (h.selected _ _ _ _ _ k _ j).trans (expW_le ?_)
  rw [y,plainExtra]
  linarith only [show 0 ≤ |C₂| * s^(2+w.P.σ) by positivity]

#print axioms strip_bound
#print axioms selected_test
#print axioms Cubes.unpicked
#print axioms Cubes.picked
end FH.P84R
