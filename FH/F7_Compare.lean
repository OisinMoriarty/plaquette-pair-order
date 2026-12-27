/-
FH.F7_Compare. Full marked-mass comparison after shifting the edge and flag prices.
-/
import FH.F7_Large
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

def prodPr (rk : RankRule) (P : Params) (H : ℝ≥0∞) (Q : Box) (w : Record)
    (G : Graph) (Fl : List Flag) (fl : FreeList) :=
  (Fl.map fun F => F.prob rk P H ⟨Q,w,G,fl,false⟩).prod

theorem prod_le (a : Invariant rk) (P : Params) (H : ℝ≥0∞) (Q : Box) (w : Record)
    (G : Graph) (Fl : List Flag) (fl : FreeList) (s d : ℝ) :
    prodPr rk P H Q w G Fl fl ≤
    prodPr rk P H Q w (lowerG G d) (fresh P s d Fl) fl := by
  unfold prodPr fresh
  induction Fl with
  | nil => exact le_rfl
  | cons F Fl ih =>
    by_cases h : fits P s F
    · simp only [List.filter_cons_of_pos h,List.map_cons,List.prod_cons,same_prob a]
      exact mul_le_mul_left' ih _
    rw [List.filter_cons_of_neg h,List.map_cons,List.prod_cons]
    exact (mul_le_of_le_one_left' (prob_le_oneF rk P H F _)).trans ih

theorem mark_le (a : Invariant rk) (P : Params) (g : ℝ) (b : Fin 3 → ℝ)
    (Φ : MPot) (ext : ExtM) (Q : Box) (w : Record) (G : Graph) (H : ℝ≥0∞)
    (Fl : List Flag) (s d : ℝ) :
    ZG P g b Φ ext Q w G (prodPr rk P H Q w G Fl) ≤
      ZG P g b Φ ext Q w (lowerG G d) (prodPr rk P H Q w (lowerG G d) (fresh P s d Fl)) := by
  change _ ≤ ZG P g b Φ ext Q w G (prodPr rk P H Q w (lowerG G d) (fresh P s d Fl))
  unfold ZG kernelF
  refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono fun ts => ?_) _
  exact mul_le_mul_left' (prod_le a P H Q w G Fl _ s d) _

def units (Q : Box) (G : Graph) (Fl : List Flag) := (nFull Q G:ℝ) + load Fl

theorem compare (a : Invariant rk) (hs : 0 < s) (hk : 0 < P.K) (hf : FlagsOk P r₀ s Q Fl)
    (r1 : 1 ≤ r₀) (p : s^(-P.δ)+d ≤ 1)
    (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (w : Record) (G : Graph) (H : ℝ≥0∞) :
    E (d*units Q G Fl-level P s*Q.vol) * Zw rk P g b Φ ext Q w G H Fl (fun _ => 1) ≤
      Zw rk P g b Φ ext Q w (lowerG G d) H (fresh P s d Fl) (fun _ => 1) := by
  have t := raised hs hk hf r1 p
  unfold Zw
  simp only [mul_one]
  rw [← mul_assoc]
  refine mul_le_mul' ?_ (mark_le a P g b Φ ext Q w G H Fl s d)
  change E _ * E (-price Q G+reward Fl) ≤ E (-price Q (lowerG G d)+reward (fresh P s d Fl))
  rw [← BP.E_add,lower_price,units]
  exact BP.E_le (by linarith only [t])
#print axioms compare
end FH.F7
