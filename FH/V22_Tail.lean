/- F.17b pays for all levels beyond a fixed cutoff, with no loss in the infinite-price branch. -/
import FH.V22_At
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

def Tails (rk : RankRule) (Y : Fixd) (kmax cq Cq : ℝ) : Prop :=
  ∃ Df0, ∀ {cs ws es q q₀ ℓ md gg},
    Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg → ∃ j, ∀ᶠ n in atTop,
      (ws n).EC rk (cs n) (es n).cnd (trR rk (cs n) (width j)) ≤ er (1/16)

theorem tails (hy : FixOk Y) (h : FH.U.F_17bv rk Y) :
    Tails rk Y kmax cq Cq := by
  obtain ⟨D,f⟩ := h 1 (allowance Y) (Y.d/4) (1/8) (by linarith [hy.dd.1]) (by norm_num)
  refine ⟨D,?_⟩
  intro cs ws es q q₀ ℓ md gg a
  obtain ⟨C,p,law⟩ := f q₀ a.positive ℓ
  let ε := 1/(32*C)
  have ep : 0 < ε := by unfold ε;positivity
  obtain ⟨j,k⟩ := cutoff hy ep
  have z := a.normal.sq.old
  refine ⟨j,?_⟩
  filter_upwards [law md cs ws gg a.normal,a.candidates hy,FH.U.ev_rates hy z 1 ep]
    with n up hc rates
  have g := (widths j)
  refine (up _ hc _ g.1 g.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd := rates.1
  have d : 0 < (cs n).D := by linarith
  have t : 0 < (cs n).T := by
    have := amp_pos (cs n).P (cs n).H d
    unfold Case.T TT; positivity
  have s := tail_factor hy (by linarith : 1 ≤ (cs n).D) (z.pri n).same (a.normal.small n) k
  have r := (div_le_iff₀ t).mpr rates.2.2.2.2
  refine (mul_le_mul_of_nonneg_left (add_le_add s r) p.le).trans_eq ?_
  unfold ε
  field_simp
  ring

#print axioms tails
end FH.V22
