/- A positive extended price limit forces the unscreened top amplitude, even when the limit is infinite. -/
import FH.V22_Infinite
import FH.V22_Raise
import FH.SH_IReady
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

def Broad (c : Case) := er (c.D^(c.P.γ/c.P.p₁)) ≤ c.Hact

theorem ratio_positive (hl : ℓ ≠ 0) : ∃ L : ℝ, 0 < L ∧ er L < ℓ := by
  have h₀ : min ℓ 1 ≠ 0 := by rw [ne_eq,min_eq_iff];simp [hl]
  have ht : min ℓ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ..)
  have p := ENNReal.toReal_pos h₀ ht
  refine ⟨(min ℓ 1).toReal/2,by positivity,?_⟩
  have a := (ENNReal.ofReal_lt_ofReal_iff p).mpr (show (min ℓ 1).toReal/2 < _ by linarith)
  rw [ENNReal.ofReal_toReal ht] at a
  exact a.trans_le (min_le_left ..)

theorem broad (hf : X.Ok) (a : FH.U.Sq rk (XF X Cs ps) cs)
    (t : Tendsto (fun n => (cs n).lam) atTop (𝓝 ℓ)) (hl : ℓ ≠ 0) :
    ∀ᶠ n in atTop, Broad (cs n) := by
  obtain ⟨L,p,l⟩ := ratio_positive hl
  filter_upwards [t.eventually_const_lt l,a.top.eventually (FH.QG.SH.Gauge.threshold hf p),
    a.top.eventually_gt_atTop 0] with n u v d
  have b : er L ≤ (cs n).Hact / er ((cs n).a * (cs n).D) := u.le
  have hp : 0 < (cs n).a := amp_pos _ _ d
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (mul_pos hp d)).ne')
    (.inl ENNReal.ofReal_ne_top),← ENNReal.ofReal_mul p.le,←mul_assoc] at b
  exact (v _ (a.pri n).same (cs n).H).trans b

#print axioms broad
end FH.V22
