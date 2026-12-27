/- The lifted price times the mandatory net count is negligible on regular walls. -/
import FH.V22_Net
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd}  {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ}
   {L : FluxSys} {s : ℕ → ℕ} {y N : ℝ}

theorem kappa_lt (hy : FixOk Y) : Y.κ₁ < -Y.P₀.γ + 1 := by
  refine hy.g5.2.2.trans ?_
  apply (div_lt_iff₀ hy.g12.1).mpr
  linarith [hy.g3]

theorem Run.mandatory (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (v : Regular cs) (hy : FixOk Y) :
    ∀ᶠ n in atTop, |((ws n).m:ℝ)| ≤ 6*(cs n).a*(cs n).D^2 := by
  obtain ⟨_,_,t⟩ := F_2_proved hy
  have b := r.normal.sq.old
  filter_upwards [b.top.eventually_ge_atTop (Y.P₀.B:ℝ)] with n hb
  have z := r.fails n
  have h := (b.pri n).same
  have m := (t _ _ _ _ h (by rw [z.cube.2];exact (v.large n).le)
    (by rw [z.cube.2,h.2.2.2.2.2.2.2.2.1];exact hb) z.cube.1 (b.pos n) z.adm.2.1).2
    (by rw [z.cube.2];exact v.openSide n)
  rw [z.cube.2] at m
  exact m

theorem Run.remainder (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (v : Regular cs) (hy : FixOk Y) (e : 0 < ε) :
    ∀ᶠ n in atTop, lifted Y (cs n)*|((ws n).m:ℝ)| ≤ ε*(cs n).T := by
  have b := r.normal.sq.old
  filter_upwards [r.mandatory v hy,b.top.eventually (little (kappa_lt hy) one_pos e 6)]
    with n m a
  have d := one_pos.trans (v.large n)
  rw [one_mul,Real.rpow_add_one d.ne',←(b.pri n).same.2.1] at a
  have p : 0 < (cs n).a := amp_pos _ _ d
  have k := a.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) d.le) e.le :
    (cs n).D^(-(cs n).P.γ) * (cs n).D * ε ≤ (cs n).a * (cs n).D * ε)
  refine (mul_le_mul_of_nonneg_left m (show 0 ≤ lifted Y (cs n) by unfold lifted;positivity)).trans ?_
  rw [lifted,show (cs n).T = (cs n).a^2*(cs n).D^3 from rfl]
  linarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ (cs n).a*(cs n).D^2 by positivity)]

#print axioms Run.remainder
end FH.V22
