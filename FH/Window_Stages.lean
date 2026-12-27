/-
For the exact C12 price the remaining short-scale case is a pure
flag test with no marks. If the selected ccl leaves one inverse
initial radius, that case follows too. No change to ccl is made.
-/
import FH.Window_Range
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

def Pure (s : Data) (k : ℕ) : Prop :=
  ∀ d J [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
  ∀ (V : CbB d J) e n (x : Fin n → V3) ρ, Input s k hor V e ∅ x ρ →
    0 < n → Bound s k hor V e ∅ x ρ

theorem short_c12 (hD : s.D.Good) (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hc : Scales s) (lc : s.LC k) (hl : Short s k) (hpu : Pure s k) : s.C12 k := by
  intro d J _ _ hor hp
  refine at_period hp hor ?_
  intro V e G n x ρ h
  by_cases hg : G = ∅
  · subst G
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact empty x ρ
    · exact hpu d J hor hp V e n x ρ h hn
  · exact paid hD hv prev hp hc lc h (marked hv hc h hl hg)

def Room (s : Data) := 1 / s.q.R₀ ≤ 1 - s.c.ccl

theorem total_ge (h : Input s k hor V e G x ρ) (hc : Scales s) (hn : 0 < n) :
    1 ≤ total ρ := by
  let i : Fin n := ⟨0,hn⟩
  have hr : 1 ≤ ρ i := by linarith [h.radius hc i]
  refine (Real.one_le_rpow hr (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  exact Finset.single_le_sum (f:=fun i => ρ i ^ (3 / 2 : ℝ))
    (fun i _ => Real.rpow_nonneg (by linarith [h.radius hc i]) _) (Finset.mem_univ i)

theorem flags (hD : s.D.Good) (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hc : Scales s) (lc : s.LC k) (hl : Short s k) (hr : Room s) : Pure s k := by
  intro d J _ _ hor hp V e n x ρ h hn
  refine paid hD hv prev hp hc lc h ?_
  unfold Paid
  refine (small hv hl).trans (le_add_of_nonneg_of_le (by positivity) ?_)
  exact le_trans hr (le_mul_of_one_le_right (sub_nonneg.mpr hc.low) (total_ge h hc hn))

theorem both (hD : s.D.Good) (hv : s.Valid) (hc : Scales s)
    (lc : ∀ j ≤ k, s.LC j) (hl : Short s k)
    (hpu : ∀ j ≤ k, 0 < j → (∀ i < j, s.Good i) → Pure s j) : s.Good k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∀ j < k, s.Good j := fun j hj =>
      ih j hj (fun i hi => lc i (by omega)) (short_mono hv hl hj.le)
        (fun i hi => hpu i (by omega))
    have c12 : s.C12 k := by
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · exact Charts.base_c12 hD hv hc (lc 0 le_rfl)
      · exact short_c12 hD hv prev hc (lc k le_rfl) hl (hpu k le_rfl hk prev)
    intro d J _ _ hor hp
    exact ⟨c12 d J hor hp,hv.lower prev (lc k le_rfl) hp hor⟩

theorem stages (hD : s.D.Good) (hv : s.Valid) (hc : Scales s)
    (lc : ∀ j ≤ k, s.LC j) (hl : Short s k) (hr : Room s) : s.Good k :=
  both hD hv hc lc hl fun j hj _ prev =>
    flags hD hv prev hc (lc j hj) (short_mono hv hl hj) hr

theorem first684 (hD : s.D.Good) (hv : s.Valid) (hc : Scales s)
    (lc : ∀ j ≤ k, s.LC j) (hk : k ≤ 684) (hr : Room s) : s.Good k :=
  stages hD hv hc lc (first hv hk) hr

end FH.RiskH.Window
#print axioms FH.RiskH.Window.both
#print axioms FH.RiskH.Window.first684
