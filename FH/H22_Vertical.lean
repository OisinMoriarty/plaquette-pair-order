import FH.H22_Position
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ}

theorem dpos (Q : Box) (x : Site) (t : ℝ) :
    HasDerivAt (position Q x) (Q.len⁻¹ • (Pi.single 2 1 : Vec)) t := by
  rw [hasDerivAt_pi]
  intro o
  fin_cases o <;> simp [position] <;> try exact hasDerivAt_const _ _
  exact ((hasDerivAt_id' t).sub_const Q.t0).div_const Q.len |>.congr_deriv (by rw [one_div])

theorem dprobe (h : Q.IsCube) (p : FHE.Smooth f) (x : Site) (t : ℝ) :
    HasDerivAt (wallProbe Q f x) (wallGrad Q f x t) t := by
  have d := (p.differentiable (by simp) (position Q x t)).hasFDerivAt
  have w := (d.comp_hasDerivAt t (dpos Q x t)).const_mul Q.s
  rw [map_smul,smul_eq_mul,←mul_assoc,←h.2.2.2,mul_inv_cancel₀ Q.hlen.ne',one_mul] at w
  rw [h.2.2.2] at w
  exact w

theorem grad_cont (p : FHE.Smooth f) (Q : Box) (x : Site) :
    Continuous (wallGrad Q f x) :=
  (FHE.grad_cont p 2).comp (continuous_iff_continuousAt.mpr fun t => (dpos Q x t).continuousAt)

theorem grad_ftc (h : Q.IsCube) (p : FHE.Smooth f) (x : Site) (s t : ℝ) :
    ∫ u in s..t, wallGrad Q f x u = wallProbe Q f x t - wallProbe Q f x s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dprobe h p x y)
    ((grad_cont p Q x).intervalIntegrable _ _)

theorem ac (h : Q.IsCube) (p : FHE.Smooth f) :
    B.ACOn Q (wallProbe Q f) (wallGrad Q f) :=
  fun x _ => ⟨(grad_cont p Q x).intervalIntegrable _ _,fun _ _ => grad_ftc h p x _ _⟩

#print axioms ac
end FH.H22
