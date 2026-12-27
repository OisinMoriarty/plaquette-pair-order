/- Mesh at a fixed depth eventually meets all geometric margins. -/
import FH.V22_Cell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

def last (j : ℕ) := 2^j-1

theorem count (j : ℕ) : last j + 1 = 2^j := Nat.sub_add_cancel (by exact Nat.one_le_two_pow)

theorem countR (j : ℕ) : (last j:ℝ) + 1 = 2^j := by exact_mod_cast count j

theorem prod_side (c : Case) (j : ℕ) : ((last j:ℝ)+1)*dyadic c j = c.D := by
  rw [countR,dyadic,mul_div_cancel₀ _ (by positivity)]

theorem fraction_le (h : 0 ≤ c.D) (j : ℕ) : dyadic c j ≤ c.D :=
  div_le_self h (one_le_pow₀ (by norm_num))

theorem fraction_top (a : FH.U.Sq rk Y cs) (j : ℕ) :
    Tendsto (fun n => dyadic (cs n) j) atTop atTop :=
  a.top.atTop_div_const (by positivity)

theorem room_eventually (a : FH.U.Sq rk Y cs) (j : ℕ) :
    ∀ᶠ n in atTop, room (dyadic (cs n) j) (last j) :=
  (fraction_top a j).eventually_ge_atTop _

theorem room.big (h : room d n) : 1024 ≤ d := by
  unfold room at h;linarith [Nat.cast_nonneg (α:=ℝ) n]

#print axioms count
#print axioms room_eventually
end FH.V22
