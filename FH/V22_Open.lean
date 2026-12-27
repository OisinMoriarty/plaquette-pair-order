/- Resolve every child of a single grid simultaneously. -/
import FH.V22_Value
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
structure Frame (rk : RankRule) (Y : Fixd) (c : Case) (q : Vec → ℝ) (Z : Finset Vec)
    (j : ℕ) (ε : ℝ) : Prop where
  unit : Unit c Z
  core : interior_all rk Y c q Z j ε
  strip : strip_all rk Y c q j ε
  size : room (dyadic c j) (last j)
  one : 1 ≤ c.D
  toll : ∀ Q : Box, FH.QG.SH.MF.toll c.P * (Q.vol/(3*dyadic c j/4)) ≤
      (primary c)^2 * Q.vol * ε

theorem Frame.claim (h : Frame rk Y c q Z j ε) (v : Valid Z j a)
    (f : Fits Q (dyadic c j) (last j)) (hi : i ∈ cells (last j)) :
    Claim rk (raised Y c) (cell Q (dyadic c j) (last j) i) (dyadic c j) (scale c (a i))
      (localRate c (cell Q (dyadic c j) (last j) i) (a i) q ε) := by
  by_cases r : inside (last j) i
  · exact h.core _ ((v i hi).1 r) _ (cell_cube f.size.pos r) rfl
  · rw [(v i hi).2 r]
    exact h.strip _ (f.block i).lg

def rate (c : Case) (Q : Box) (a : Ix → Vec) (q : Vec → ℝ) (j : ℕ) (ε : ℝ) :=
  toll c.P * (Q.vol/(3*dyadic c j/4)) +
  ∑ i ∈ cells (last j), localRate c (cell Q (dyadic c j) (last j) i) (a i) q ε

theorem Frame.bound (h : Frame rk Y c q Z j ε) (v : Valid Z j a)
    (f : Fits Q (dyadic c j) (last j)) (hb : n3 b ≤ 1) (p : Paper rk (raised Y c)) :
    Bound rk (raised Y c) G (currentField c.P G (board c a v f h.unit hb).val) Q c.D
      (rate c Q a q j ε) :=
  f.bound p ((board c a v f h.unit hb).val_unit.addVert _ _)
    ((board c a v f h.unit hb).val_unit.isMeas _ _) (fraction_le (zero_le_one.trans h.one) j)
    fun _ hi => (h.claim v f hi).openBound (board_val h.unit v f hb hi)

#print axioms Frame.bound
end FH.V22
