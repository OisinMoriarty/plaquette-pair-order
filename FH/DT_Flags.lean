/-
The zero-field count of checkerboards is controlled by cylinder estimates with any subset of a separated class prescribed.
-/
import FH.DT_Entropy
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}
theorem cover_mass (ms : MeasT Φ m) [Fintype α] (b : Entropy P m i D α)
    {X : THist → ℝ} {Y : α → THist → ℝ≥0∞} (me : ∀ v, HM (Y v))
    (a : ∀ v, ZperF P Φ m 0 (Y v) ≤ er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i)))
    (u : ∀ h, ∃ v, er (Real.exp (X h)) ≤ Y v h) :
    Budget P Φ m i (C+D) X := by
  unfold Budget
  refine le_trans (b:=ZperF P Φ m 0 (fun h => ∑ v, Y v h)) (zf_mono ?_) ?_
  · intro h
    obtain ⟨v,hv⟩ := u h
    exact le_trans (b:=Y v h) hv
      (Finset.single_le_sum (f:=fun v => Y v h) (fun _ _ => zero_le _) (Finset.mem_univ v))
  rw [zf_sum ms _ Y (fun v _ => me v)]
  refine (Finset.sum_le_sum (fun v _ => a v)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring


def tally [Fintype α] (f : α → Bool) := ∑ x, if f x then (1:ℝ) else 0

theorem prescribe [Fintype α] [DecidableEq α] {f : THist → α → Bool}
    (ms : MeasT Φ m) (me : Seen f) (b : Entropy P m i D (α → Bool))
    (p : ∀ g : α → Bool, ZperF P Φ m 0
      (fun h => if ∀ x, g x = true → f h x = true then 1 else 0) ≤
       er (Real.exp (P.p*(m:ℝ)^3 + C*fee P m i - r*tally g))) :
    Budget P Φ m i (C+D) (fun h => r*tally (f h)) := by
  let I := fun (g v : α → Bool) => if ∀ x, g x = true → v x = true then (1:ℝ≥0∞) else 0
  let Y := fun g h => er (Real.exp (r*tally g)) * I g (f h)
  refine cover_mass ms b (Y:=Y) (fun g => (me.use (fun v => er (Real.exp (r*tally g)) * I g v)).out)
    (fun g => ?_) (fun h => ⟨f h,?_⟩)
  · unfold Y
    rw [zf_smul _ ENNReal.ofReal_ne_top]
    refine le_trans (mul_le_mul_left' (p g) _) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  · simp [I,Y]

def locks (m L i : ℕ) [NeZero m] [NeZero L] (t : ℝ) (c : Hues i) (h : THist)
    (x : flatRoots m L i c) : Bool :=
  decide (chip m L t i h x = 1)

theorem seen_locks (m L i : ℕ) [NeZero m] [NeZero L] (t : ℝ) (c : Hues i) :
    Seen (locks m L i t c) :=
  (seen_chip m L t i).use (fun x (y : flatRoots m L i c) => decide (x y = 1))

theorem lock_count (m L i : ℕ) [NeZero m] [NeZero L] (t : ℝ) (c : Hues i) (h : THist) :
    tally (locks m L i t c h) = ∑ z ∈ flatRoots m L i c, chip m L t i h z := by
  unfold tally
  rw [← Finset.sum_attach (flatRoots m L i c) (chip m L t i h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold locks chip
  split <;> simp_all
end Net
end FH.DT
#print axioms FH.DT.Net.prescribe
#print axioms FH.DT.Net.lock_count

