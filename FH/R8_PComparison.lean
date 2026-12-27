/-
FH.R8_PComparison. The open pressure of every admissible prefix exists.
The remaining question is the numerical comparison with the pressure of
the original model. This file keeps exactly that comparison, and proves
both directions between it and the old existential field.
-/
import FH.R8_PRate
import FH.R8_GP
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
open FHG (Model Fix3 Par Thr InI Sub Pref prm)
open FH.T (pull caseOf)
variable [FHGR.U.Item3] {rk : RankRule} {M : Model} {F : Fix3} {Cp str Cs ps s₀ : ℝ}

def PressComparison (rk : RankRule) (M : Model) (F : Fix3) (Cp str s₀ : ℝ) : Prop :=
  ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → FHGR.U.SPrAll (pull rk) M F q t s₀ D →
    InI M F q D μ → Sub M q.ε μ m → FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
      |pressure (st (caseOf M F q μ m D ⊤ ⊤)) str - (prm M F q μ m).p| ≤ Cp / D

theorem fixed_cases (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hst : StdAt M Cs ps)
    (hs : 0 ≤ str) :
    ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → q.Ok F t → InI M F q D μ → Sub M q.ε μ m →
      FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
      Fixed (st (caseOf M F q μ m D ⊤ ⊤)) str Cs (Pref M F q μ D) := by
  obtain ⟨t, ht⟩ := hst F hF hτ
  let t' : Thr := ⟨Cs, fun _ _ _ _ => 0, 1, one_pos⟩
  refine ⟨t.sup t', fun q D μ m d1 hq hi hm hp => ?_⟩
  obtain ⟨mu, nu, -⟩ := ht q hq.left D μ m d1 hi hm
  have hcs : Cs ≤ q.Df := hq.right.Df.1
  have h1 : Cs * q.ε₀ ≤ 1 := (mul_le_mul_of_nonneg_right hcs hq.e0.1.le).trans
    (by rw [mul_comm]; exact hq.e0.2.2)
  have hν : |(prm M F q μ m).ν - 1| ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact nu.trans h1) zero_le_one
  refine ⟨⟨rfl, hp⟩, mu, ?_, hs⟩
  change |(prm M F q μ m).ν| ≤ 6
  rw [abs_le] at hν ⊢
  constructor <;> linarith [hν.1, hν.2]

theorem press_iff (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hst : StdAt M Cs ps)
    (hs : 0 ≤ str) : Press rk M F Cp str s₀ ↔ PressComparison rk M F Cp str s₀ := by
  obtain ⟨t, fixed⟩ := fixed_cases hF hτ hst hs
  constructor
  · rintro ⟨t0, old⟩
    refine ⟨t0.sup t, fun q D μ m hd spr hi hm hp => ?_⟩
    obtain ⟨p, hc, hp'⟩ := old q D μ m hd spr.left hi hm hp
    have eq := pres_eq (C := caseOf M F q μ m D ⊤ ⊤) (p := pressure _ str) (p' := p)
      (fixed q D μ m hd spr.1.right hi hm hp).pres hp'
    rwa [eq]
  · rintro ⟨t0, old⟩
    exact ⟨t0.sup t, fun q D μ m hd spr hi hm hp =>
      ⟨_, old q D μ m hd spr.left hi hm hp, (fixed q D μ m hd spr.1.right hi hm hp).pres⟩⟩

end FH.R8
#print axioms FH.R8.press_iff
