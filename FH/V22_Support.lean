/- The comparison is valid under the original marked density including the edge source factors. -/
import FH.V22_Trials
import FH.SH_ISplit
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

theorem support_bill (hD : 1 < c.D) (hδ : 0 < c.P.δ)
    (rate : B9 c.P c.D c.H c.Hact)
    {b₁ b₂ : FreeList → ℝ≥0∞}
    (a : ∀ fl, E17.Support c w fl → value c w c.g fl * b₁ fl ≤ b₂ fl) :
    bill w.Q (fun fl => value c w c.g fl * b₁ fl) ≤ bill w.Q b₂ := by
  have ct : {y | y ∈ BP.slots w.Q}.Countable := (show {y | y ∈ BP.slots w.Q}.Finite from
    (BP.slots w.Q).finite_toSet).countable
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas w.Q n)).2
      ((FH.HX.Sh.ne_ae' ct).mono fun ts hts h => ?_))
  by_cases hv : value c w c.g ⟨n,ts,ev⟩ = 0
  · simp [hv]
  have hz : c.g ^ nSrc w.Q w.G ≠ 0 := by
    intro z
    apply hv
    simp [value,FH.QG.SH.Gauge.front,z]
  exact a _ (E17.positive hD hδ rate hz h hts (right_ne_zero_of_mul hv))

def increment (Y : Fixd) (c : Case) := c.Hact.toReal - lifted Y c

theorem pay (Y : Fixd) (c : Case) (w : Wit) (fl : FreeList) (h : 0 < c.D) :
    value c w c.g fl * er (Real.exp (increment Y c * (w.h fl).M)) ≤
    value c w (raised Y c).g fl := by
  have a : c.g ≤ Real.exp (-(increment Y c)) * (raised Y c).g := by
    rw [raised_g Y h,←Real.exp_add,increment,Case.g,gOf]
    split_ifs
    · exact (Real.exp_pos _).le
    exact le_of_eq (by congr 1;ring)
  have b := mul_le_mul_right' (value_pull (FH.U.gOf_nn _).1 a c w fl)
    (er (Real.exp (increment Y c * (w.h fl).M)))
  rw [mul_right_comm _ (value _ _ _ _),expo,neg_mul,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one,one_mul] at b
  exact b

#print axioms support_bill
#print axioms pay
end FH.V22
