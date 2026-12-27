/-
  One density for a marked path, with separate factors for free and prescribed pins.
-/
import FH.SH_ICash
import FH.SH_IWall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def front (w : Wit) (g : ℝ) :=
  er (g ^ nSrc w.Q w.G * Real.exp (edgeX w.Q 1 w.G fun _ => w.b))

def piece (c : Case) (w : Wit) (g : ℝ) (fl : FreeList) :=
  weight c.P g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi
    (presG w.Q w.wall w.G) fl.2.1 fl.2.2

def value (c : Case) (w : Wit) (g : ℝ) (fl : FreeList) := front w g * piece c w g fl

theorem front_ne_top (w : Wit) (g : ℝ) : front w g ≠ ⊤ := ENNReal.ofReal_ne_top

theorem front_pull (hg : 0 ≤ g) (h : g ≤ Real.exp (-d)*g') (w : Wit) :
    front w g ≤ er (Real.exp (-d * nSrc w.Q w.G)) * front w g' := by
  unfold front
  have h₁ := pow_le_pow_left₀ hg h (nSrc w.Q w.G)
  rw [mul_pow,← Real.exp_nat_mul,mul_comm _ (-d)] at h₁
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)

theorem piece_pull (hg : 0 ≤ g) (h : g ≤ Real.exp (-d)*g') (c : Case) (w : Wit)
    (fl : FreeList) :
    piece c w g fl ≤ er (Real.exp (-d * nPins fl)) * piece c w g' fl := by
  have h₁ := FH.N8.amp_pull (P:=c.P) fl.2.2 hg h
  unfold piece weight
  dsimp only
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  · exact zero_le _

theorem value_pull (hg : 0 ≤ g) (h : g ≤ Real.exp (-d)*g') (c : Case) (w : Wit)
    (fl : FreeList) :
    value c w g fl ≤ er (Real.exp (-d * (w.h fl).M)) * value c w g' fl := by
  have h₁ := mul_le_mul' (front_pull hg h w) (piece_pull hg h c w fl)
  rw [mul_mul_mul_comm,expo,← mul_add,add_comm (nSrc _ _:ℝ),← Nat.cast_add] at h₁
  exact h₁

theorem pins_bound (h : FH.U.WitOk rk w c Cb) (hw : w.adm)
    (hy : value c w g fl ≠ 0) : |(w.m:ℝ)| ≤ (w.h fl).M := by
  have hc := h.wall
  rw [if_pos hw] at hc
  have he : piece c w g fl ≠ 0 := right_ne_zero_of_mul hy
  have hm : w.m.natAbs ≤ (w.h fl).M :=
    FH.U.pins_ge h.graph.toGraphOk hc.2 hc.1.2.1 (fun a ha => (hc.1.1 a ha).1) he
  simpa using (Nat.cast_le (α:=ℝ)).mpr hm

#print axioms value_pull
#print axioms pins_bound
end FH.QG.SH.Gauge
