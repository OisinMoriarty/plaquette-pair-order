/-
  The lower bound for the actual witness mass, with a finite correction even when the allowed price is infinite.
-/
import FH.SH_ITop
import FH.KQ_R13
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

def surcharge (c : Case) (w : Wit) := if w.adm then (Hm c.Hact w.m).toReal else 0

theorem low (h : FH.U.WitOk rk w c Cb) :
    er (Real.exp (c.P.p*w.Q.vol - w.B - surcharge c w)) ≤ w.mass rk c (fun _ => 1) := by
  have he := h.big
  apply FH.KQ.low_iff.mp
  unfold lower
  rw [EReal.coe_sub]
  apply EReal.sub_le_of_le_add
  unfold surcharge
  split_ifs at he ⊢ with hw
  · rwa [EReal.coe_ennreal_toReal (hm_finite h hw)]
  · simpa only [EReal.coe_zero] using he

theorem admitted (hw : w.adm) : surcharge c w = c.Hact.toReal * |(w.m:ℝ)| := by
  rw [surcharge,if_pos hw,Hm,ENNReal.toReal_mul,ENNReal.toReal_natCast,Int.cast_natAbs,Int.cast_abs]

theorem simple (h : FH.U.WitOk rk w c Cb) (hb : 0 ≤ β)
    (hp : FH.F8.Price X (3/4*c.D) c.H Ha)
    (hz : c.g ≤ Real.exp (-β) * gOf Ha) :
    Nonempty (Offer rk X c w β (surcharge c w)) := by
  apply Shift.done (d:=0) _ h hb hp (low h)
  exact ⟨fun _ _ => by simp,by simpa using hz,fun _ => rfl⟩

#print axioms low
#print axioms simple
end FH.QG.SH.Gauge
