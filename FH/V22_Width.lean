/- Uniform size and lattice control for the terminal cell as well. -/
import FH.V22_Space
import FH.F_Cite4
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
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

def room (d : ℝ) (n : ℕ) := 1024*((n:ℝ)+1) ≤ d

theorem room.one (h : room d n) : 1 ≤ d := by
  unfold room at h;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem room.pos (h : room d n) : 0 < d := one_pos.trans_le h.one

theorem room.z (h : room d n) : 0 < Lof d := by
  have l := (abs_le.mp (FH.Lof_near h.pos.le)).1
  unfold room at h
  exact_mod_cast (show (0:ℝ) < Lof d by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem residual (h : room d n) (e : |(L:ℝ)-(n+1:ℝ)*d| ≤ 128) :
    3*d/4 ≤ (L:ℝ) - n*Lof d ∧ (L:ℝ) - n*Lof d < 2*(3*d/4) := by
  obtain ⟨a,b⟩ := abs_le.mp (FH.Lof_near h.pos.le)
  obtain ⟨e1,e2⟩ := abs_le.mp e
  have v : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold room at h
  constructor <;> linarith [mul_le_mul_of_nonneg_left a v,mul_le_mul_of_nonneg_left b v]

theorem residual_le (h : room d n) (e : |(L:ℝ)-(n+1:ℝ)*d| ≤ 128) :
    n*Lof d ≤ L := by
  exact_mod_cast (show (n:ℝ)*Lof d ≤ L by linarith [h.pos,(residual h e).1])

theorem width_ok (h : room d n) (e : |(L:ℝ)-(n+1:ℝ)*d| ≤ 128) (i : ℕ) :
    3*d/4 ≤ (zwidth L (Lof d) n i : ℝ) ∧ (zwidth L (Lof d) n i : ℝ) < 2*(3*d/4) := by
  rw [zwidth]
  split_ifs
  · rw [Nat.cast_sub (residual_le h e),Nat.cast_mul]
    exact residual h e
  obtain ⟨a,b⟩ := abs_le.mp (FH.Lof_near h.pos.le)
  unfold room at h
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

#print axioms residual_le
#print axioms width_ok
end FH.V22
