/- Geometric cutoff and the price lift. The ambient scale still has amplitude D^(-γ). -/
import FH.V22_Broad
import FH.V22_Local
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

def power (Y : Fixd) := Y.κ₁ * Y.P₀.p₁ / Y.P₀.γ
def span (Y : Fixd) (c : Case) := c.D^(power Y)
def cut (Y : Fixd) (c : Case) := (1/2)*c.D^(power Y / 2)

theorem power_lt (hf : X.Ok) :
    0 < power (XF X Cs ps) ∧ power (XF X Cs ps) < 1 := by
  have hγ : 0 < X.X.P₀.γ := hf.gpos
  have p := hf.x.g12.1
  have hκ := ((FHGR.exps hf).2.2.1).trans hf.x.g5.1
  change 0 < X.X.κ₁ * X.X.P₀.p₁ / X.X.P₀.γ ∧ X.X.κ₁ * X.X.P₀.p₁ / X.X.P₀.γ < 1
  exact ⟨by positivity,(div_lt_one hγ).mpr ((lt_div_iff₀ p).mp hf.x.g5.2.2)⟩

theorem cut_lt (hy : 0 < c.D) (Y : Fixd) : 2 * cut Y c ^ 2 ≤ span Y c := by
  unfold cut span
  rw [mul_pow,sq (c.D^(power Y / 2)),← Real.rpow_add hy,add_halves]
  linarith [show 0 ≤ c.D^power Y by positivity]

theorem high_span (hf : X.Ok) (a : SameP (XF X Cs ps).P₀ c.P) (hd : 1 < c.D) :
    High c.P (span (XF X Cs ps) c) (raised (XF X Cs ps) c).H := by
  have hγ : 0 < X.X.P₀.γ := hf.gpos
  have p := hf.x.g12.1
  have h : 0 < c.D := by linarith
  apply high hf a (Real.one_lt_rpow hd (power_lt (Cs:=Cs) (ps:=ps) hf).1) ENNReal.ofReal_ne_top
  rw [←Real.rpow_mul h.le,a.2.1,a.2.2.2.2.2.1]
  change er (c.D^(X.X.κ₁ * X.X.P₀.p₁ / X.X.P₀.γ * (X.X.P₀.γ / X.X.P₀.p₁))) ≤
    er (c.D^X.X.κ₁)
  rw [show X.X.κ₁ * X.X.P₀.p₁ / X.X.P₀.γ * (X.X.P₀.γ / X.X.P₀.p₁) = X.X.κ₁ by field_simp]

theorem Broad.amplitude (h : Broad c) (hf : X.Ok) (a : SameP X.X.P₀ c.P)
    (hr : B9 c.P c.D c.H c.Hact) (hd : 1 < c.D) :
    c.a = primary c := by
  have h₀ : 0 < c.D := by linarith
  have p : 0 < c.P.p₁ := by rw [a.2.2.2.2.2.1];exact hf.x.g12.1
  have t : TT c.P c.H c.D = (primary c)^2*c.D^3 := by
    by_cases t : c.H = ⊤
    · rw [t];exact top_T p h₀
    exact (high hf a hd t (h.trans hr.2)).scale _ h₀ le_rfl
  have v : c.a^2 = (primary c)^2 := mul_right_cancel₀ (by positivity : c.D^3 ≠ 0) t
  have hp : 0 < primary c := Real.rpow_pos_of_pos h₀ _
  exact (sq_eq_sq₀ (show 0 ≤ c.a from (amp_pos _ _ h₀).le) hp.le).mp v

#print axioms high_span
#print axioms Broad.amplitude
end FH.V22
