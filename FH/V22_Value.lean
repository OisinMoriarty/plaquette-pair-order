/- Keep the actual background slope, and insert minus that slope on every piece. -/
import FH.V22_Family
import FH.I17_Region
import FH.SH_YMoments
import FH.KQ_Mono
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
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} {H : MHist}
def Valid (Z : Finset Vec) (j : ℕ) (a : Ix → Vec) : Prop :=
  ∀ i ∈ cells (last j), (inside (last j) i → a i ∈ Z) ∧ (¬inside (last j) i → a i = 0)

def Unit (c : Case) (Z : Finset Vec) : Prop := ∀ z ∈ Z, n3 (scale c z) ≤ 1

theorem unit_eventually (hf : X.Ok) (a : FH.U.Sq rk (XF X Cs ps) cs) (Z : Finset Vec) :
    ∀ᶠ n in atTop, Unit (cs n) Z := by
  unfold Unit
  rw [eventually_all_finset]
  intro z _
  have t := ((tendsto_rpow_neg_atTop hf.gpos).comp a.top).mul_const (n3 z)
  rw [zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds one_pos),a.top.eventually_ge_atTop 0] with n v hd
  have eq : scale (cs n) z = ((cs n).D^(-X.X.P₀.γ)) • z := by
    unfold scale;rw [(a.pri n).same.2.1];rfl
  rw [eq,KQ.n3_smul (by positivity)]
  exact v.le

def board (c : Case) (a : Ix → Vec) (h : Valid Z j a)
    (f : Fits Q (dyadic c j) (last j)) (u : Unit c Z) (hb : n3 b ≤ 1) : Boxes Ix where
  I := cells (last j)
  R := cell Q (dyadic c j) (last j)
  z i := scale c (a i) - b
  b := b
  sep := I17.pieces f.division.some.dv
  small := hb
  unit i hi := by
    rw [add_sub_cancel]
    by_cases r : inside (last j) i
    · exact u _ ((h i hi).1 r)
    rw [(h i hi).2 r,scale_zero]
    simp [n3]

theorem board_val (u : Unit c Z) (h : Valid Z j a)
    (f : Fits Q (dyadic c j) (last j)) (hb : n3 b ≤ 1) (hi : i ∈ cells (last j)) :
    EqualOn (board c a h f u hb).val (cell Q (dyadic c j) (last j) i) (scale c (a i)) := by
  intro x hx t hl hu
  rw [(board c a h f u hb).val_in x t hi ((point_in x t).2 ⟨hx,hl.le,hu⟩)]
  exact add_sub_cancel _ _

#print axioms board_val
#print axioms unit_eventually
end FH.V22
