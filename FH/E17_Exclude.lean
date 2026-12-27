/-
FH.E17_Exclude. The first half of the first claim of F.17 for all the current witness sequences.
-/
import FH.E17_Average
import FH.Hot8_Moments
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem excludes (hy : FixOk X) (hk : 0 < κ₀)
    (hw : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
      r.avg (fun Q' => if Excl Q' then 1 else 0) < 1/20 := by
  have k : (0:ℝ) < X.P₀.K := by exact_mod_cast (show 0 < X.P₀.K by have := hy.kk.2.1;omega)
  let A := (2:ℝ)*X.P₀.K^2
  have ha : 0 < A := by unfold A;positivity
  filter_upwards [hw.sq.old.top.eventually_ge_atTop (8192/(8*κ₀)*A)] with n h
  intro r hr
  have x := hr.1
  rw [(hw.sq.old.pri n).same.2.2.2.2.2.2.2.2.2] at x
  have low := ((le_div_iff₀ ha).mpr h).trans x
  have p : 0 < r.r := lt_of_lt_of_le (by positivity) low
  refine avg p (hk.trans_le hr.2.2.2.1) hr.2.2.1 ?_
  have q := (div_le_iff₀ (show 0 < 8*κ₀ by positivity)).mp low
  rw [mul_comm r.r] at q
  exact q.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr.2.2.2.1 (by norm_num)) p.le)

def Failures (rk : RankRule) (X : Fixd) : Prop := ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, U.WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (c n).P (c n).D c₀ κ₀ (w n).Q →
    (w n).EC rk (c n) r (fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0) ≤ er e

theorem of_failures (hy : FixOk X) (a : Failures rk X) : U.F_17av rk X := by
  intro Cb CA c₀ κ₀ hc hk
  obtain ⟨d,p⟩ := a Cb CA c₀ κ₀ hc hk
  refine ⟨d,?_⟩
  intro q hq ℓ md cs ws gg hw e he
  filter_upwards [p q hq ℓ md cs ws gg hw e he,excludes (c₀:=c₀) hy hk hw] with n a b
  exact fun r hr => ⟨b r hr,a r hr⟩

#print axioms excludes
#print axioms of_failures
end FH.E17
