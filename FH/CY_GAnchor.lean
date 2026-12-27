/-
Put an arbitrary real probe center in the fundamental period without changing the induced box. The spatial residue is carried by its phase.
-/
import FH.CY_GEmpty
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ b₀ : V3} {v : Cv8} {u r : ℝ}

def drops (d : ℕ) (x : ℝ) := (d:ℤ)*⌊x/d⌋
def home (d : ℕ) (x : ℝ) := x - (drops d x:ℝ)
def inside (d J : ℕ) (a : V3) : V3 := (home d a.1,home d a.2.1,home J a.2.2)
def offset (d : ℕ) (a : V3) : Site := (drops d a.1,drops d a.2.1)
def moved (d : ℕ) (a : V3) (v : Cv8) := adjust (offset d a) (phs v)

theorem home_mem (d : ℕ) [NeZero d] (x : ℝ) : 0 ≤ home d x ∧ home d x < d := by
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 := (le_div_iff₀ h).mp (Int.floor_le (x/d))
  have h2 := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x/d))
  unfold home drops;push_cast
  constructor <;> linarith

theorem offset_eq (d J : ℕ) (a : V3) :
    inside d J a + FH.RiskH.Translate.point (offset d a) (drops J a.2.2) = a := by
  ext <;> simp [inside,home,FH.RiskH.Translate.point,offset]

omit [NeZero J] in
theorem offset_per (a : V3) : Periodic d J (offset d a) (drops J a.2.2) := by
  constructor
  · exact fun x => tp_eq.mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · exact ⟨_,rfl⟩

theorem shifted (d J : ℕ) (a : V3) (v : Cv8) (u : ℝ) (c : V3) :
    FH.RiskH.Translate.shift (offset d a) (drops J a.2.2)
      (FHG.cand (moved d a v) (inside d J a) u c) = FHG.cand (phs v) a u c := by
  rw [moved,candidate,offset_eq]

theorem over (d : ℕ) [NeZero d] (x : ℝ) (k : ℤ) :
    |cdf d (home d x + k*d - x)| ≤ 0 := by
  refine (cdf_min dpos _ (k-⌊x/d⌋)).trans ?_
  rw [show home d x + k*d - x - d * (↑(k - ⌊x / d⌋):ℝ) = 0 by
    unfold home drops;push_cast;ring,abs_zero]

def translateV (d J : ℕ) (a : V3) (c : ℤ × ℤ × ℤ) : V3 :=
  (a.1 + c.1*d,a.2.1 + c.2.1*d,a.2.2 + c.2.2*J)

theorem over_zero (a : V3) (c : ℤ × ℤ × ℤ) :
    dP d J (translateV d J (inside d J a) c) a ≤ 0 :=
  max_le (over d _ _) (max_le (over d _ _) (over J _ _))

#print axioms shifted
end FH.CY.GT
