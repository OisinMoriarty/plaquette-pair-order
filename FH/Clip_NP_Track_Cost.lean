/-
C17 on retained histories bounds each hull fibre in the full analytic
disc. The arithmetic and the counting factor are unchanged.
-/
import FH.Clip_NP_Track_Base
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k i : ℕ} {hor : Bool}

open Inset (V)
abbrev disc (s : Data) (k : ℕ) := s.c.del s.q.R₀ (k+1)

def cost (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ)
    (a : (V s d J hor k).ι) := supN (disc s k) ((pot (chosen s.g d J) (V s d J hor k)).val a)

def budget (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ)
    (T : Finset (Pl d × Fin J)) :=
  ∑' a, if hul (d:=d) (J:=J) ((V s d J hor k).sup a) = T then cost s d J hor k a else 0

theorem all_le (p1 : Prior s d J hor (k+1)) :
    ∑' a, (if ((V s d J hor k).sup a).Nonempty then cost s d J hor k a else 0) ≤
    ((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er (xj s.c s.q.R₀ k) := by
  have h : FH.C.C17 s.c s.q.R₀ (k+1)
      (pot (chosen s.g d J) ((s.S d J hor k).1.add (V s d J hor k))) := p1.c17
  rw [Inset.pot_add] at h
  refine (all_sum (P:=model s.g d J s.P hor) (fun a => (V s d J hor k).sup a) _).trans
    ((Finset.sum_le_sum fun z _ => Inset.new_sum (fun _ => rfl) h z).trans (le_of_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  congr 2
  show Fintype.card ((Pl d × Fin J) × Option (Fin 3)) = _
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  ring

theorem finite (p1 : Prior s d J hor (k+1)) {T : Finset (Pl d × Fin J)}
    (hT : T.Nonempty) : budget s d J hor k T ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (all_le p1))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hul_ne (h1 ▸ hT)) h2
  · exact zero_le _
  · exact zero_le _


theorem fibre (p1 : Prior s d J hor (k+1)) (hK : 0 ≤ (xj s.c s.q.R₀ k)) {n : ℕ} (hd : d ≤ n) (hJ : J ≤ n) (z : Cell)
    (S : Finset (Finset Cell)) (hS : ∀ X ∈ S, z ∈ X) : open Classical in
    ∑ X ∈ S, (1 + (FH.cdiam X : ℝ)) ^ 6 * (if fits d J X then (budget s d J hor k (img d J X)).toReal else 0) ≤ 4 * (1 + (n : ℝ)) ^ 12 * (xj s.c s.q.R₀ k) := by
  classical
  set V := V s d J hor k
  set N := cost s d J hor k
  have inn : ∀ {X}, fits d J X → (img d J X).Nonempty := fun h => (h.1.image _).image _
  have key : ∑ X ∈ S, er ((1 + (FH.cdiam X : ℝ)) ^ 6) * (if fits d J X then budget s d J hor k (img d J X) else 0) ≤ er ((1 + (n:ℝ)) ^ 6) * (((d * d * J : ℕ) : ℝ≥0∞) * (((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er (xj s.c s.q.R₀ k))) := by
    calc _ ≤ ∑ X ∈ S, er ((1 + (n:ℝ)) ^ 6) * ∑' a, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          refine Finset.sum_le_sum fun X hX => ?_
          by_cases h : fits d J X
          · simp only [h, true_and]
            refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 6)) _
            have := diam_fits h
            have m1 : ((max d J : ℕ) : ℝ) ≤ n := by exact_mod_cast max_le hd hJ
            linarith
          · simp only [if_neg h, mul_zero]; exact zero_le _
      _ = er ((1 + (n:ℝ)) ^ 6) * ∑' a, ∑ X ∈ S, (if fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X then N a else 0) := by
          rw [← Finset.mul_sum, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      _ ≤ er ((1 + (n:ℝ)) ^ 6) * ∑' a, ((d * d * J : ℕ) : ℝ≥0∞) * (if (V.sup a).Nonempty then N a else 0) := by
          refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun a => ?_) _
          rw [← Finset.sum_filter]
          by_cases ne : (V.sup a).Nonempty
          · rw [Finset.sum_const, nsmul_eq_mul, if_pos ne]
            exact mul_le_mul_right' (by exact_mod_cast fib_card S z hS _) _
          · rw [Finset.filter_eq_empty_iff.2 fun X hX (h : fits d J X ∧ hul (d := d) (J := J) (V.sup a) = img d J X) => ne (hul_ne (h.2 ▸ inn h.1)), Finset.sum_empty]; exact zero_le _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (mul_le_mul_left' (all_le p1) _) _
  have fin : ∀ X, (if fits d J X then budget s d J hor k (img d J X) else 0) ≠ ⊤ := fun X => by
    split_ifs with h
    · exact finite p1 (inn h)
    · exact ENNReal.zero_ne_top
  have re := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))) key
  rw [ENNReal.toReal_sum (fun X _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin X)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hK, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at re
  refine (le_of_eq (Finset.sum_congr rfl fun X _ => ?_)).trans (re.trans ?_)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; congr 1; split_ifs <;> simp
  · have v : ((d * d * J : ℕ) : ℝ) ≤ (1 + (n:ℝ)) ^ 3 := by
      push_cast
      have h1 : (d:ℝ) ≤ 1 + n := by have : (d:ℝ) ≤ n := by exact_mod_cast hd
                                    linarith
      have h2 : (J:ℝ) ≤ 1 + n := by have : (J:ℝ) ≤ n := by exact_mod_cast hJ
                                    linarith
      calc (d:ℝ) * d * J ≤ (1 + n) * (1 + n) * (1 + n) := by gcongr
        _ = _ := by ring
    calc (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * (((4 * (d * d * J) : ℕ) : ℝ) * (xj s.c s.q.R₀ k))) = 4 * (1 + (n:ℝ)) ^ 6 * (((d * d * J : ℕ) : ℝ) * ((d * d * J : ℕ) : ℝ)) * (xj s.c s.q.R₀ k) := by push_cast; ring
      _ ≤ 4 * (1 + (n:ℝ)) ^ 6 * ((1 + (n:ℝ)) ^ 3 * (1 + (n:ℝ)) ^ 3) * (xj s.c s.q.R₀ k) := by gcongr
      _ = _ := by ring



end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.fibre
