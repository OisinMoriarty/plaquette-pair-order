/-
  At zero activity a path has no free or prescribed pins. A positive admitted mass therefore forces zero net charge.
-/
import FH.SH_IShift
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

theorem value_finite (c : Case) (w : Wit) (g : ℝ) (fl : FreeList) :
    value c w g fl ≠ ⊤ := by
  apply ENNReal.mul_ne_top (front_ne_top _ _)
  unfold piece weight
  dsimp only
  split <;> finiteness

theorem inactive (h : value c w 0 fl ≠ 0) : (w.h fl).M = 0 := by
  have he := value_pull (d:=1) (g':=0) (le_refl (0:ℝ)) (by simp) c w fl
  have hf := value_finite c w 0 fl
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hu
  have ht := (le_mul_iff_one_le_left (ENNReal.toReal_pos h hf)).mp hu
  rw [Real.one_le_exp_iff] at ht
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast (show ((w.h fl).M:ℝ) ≤ 0 by linarith))

theorem mass_nonzero (h : FH.U.WitOk rk w c Cb) : w.mass rk c (fun _ => 1) ≠ 0 := by
  intro hz
  have ht := h.big
  rw [hz,logZ,if_pos rfl,EReal.bot_add] at ht
  exact EReal.coe_ne_bot _ (le_bot_iff.mp ht)

theorem exists_path (h : FH.U.WitOk rk w c Cb) : ∃ fl, value c w c.g fl ≠ 0 := by
  by_contra! hh
  apply mass_nonzero h
  rw [mass_eq]
  simp [hh,bill]

theorem net_top (h : FH.U.WitOk rk w c Cb) (hw : w.adm) (ha : c.Hact = ⊤) : w.m = 0 := by
  obtain ⟨fl,hv⟩ := exists_path h
  have he := pins_bound h hw hv
  rw [show c.g = 0 by simp [Case.g,gOf,ha]] at hv
  rw [inactive hv,Nat.cast_zero,abs_nonpos_iff,Int.cast_eq_zero] at he
  exact he

theorem hm_finite (h : FH.U.WitOk rk w c Cb) (hw : w.adm) : Hm c.Hact w.m ≠ ⊤ := by
  by_cases ha : c.Hact = ⊤
  · simp [Hm,net_top h hw ha]
  · exact ENNReal.mul_ne_top ha (by finiteness)

#print axioms inactive
#print axioms hm_finite
end FH.QG.SH.Gauge
