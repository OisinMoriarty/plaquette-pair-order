/-
A small real field can spend at most half an edge per routed link, including across a period seam.
-/
import FH.CY_GFlags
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

variable {N : ℕ} {a : Fin N → V3} {ρ : Fin N → ℝ} {ρ₀ ρ₁ : ℝ}

open FH.RiskH.Prim
variable {Ct ct Λ : ℝ} {rk : FHG.RankRule} {hor : Bool}

def SmallField (f : FHG.Fld) := |f.s| ≤ 1/2 ∧ ∀ i, |f.vec i| ≤ 1/6

theorem smallField (h : f.nm ≤ 1/6) : SmallField f := by
  rw [FHG.Fld.nm,Real.sqrt_le_iff] at h
  have u := h.2
  have a := sq_nonneg f.b1
  have b := sq_nonneg f.b2
  have c := sq_nonneg f.v
  have p := sq_nonneg f.s
  constructor
  · rw [abs_le];constructor <;> nlinarith
  intro i
  fin_cases i <;> simp [FHG.Fld.vec,abs_le] <;> constructor <;> nlinarith

theorem nearby {x y : Site × ℝ} (h : FHG.EdgeKind x y) :
    |((y.1.1 - x.1.1 : ℤ):ℝ)| ≤ 1 ∧ |((y.1.2-x.1.2 : ℤ):ℝ)| ≤ 1 ∧ |y.2-x.2| ≤ 1 := by
  rcases h with h | h | h
  · have a := h.1
    unfold adjacent at a
    have hx : |y.1.1-x.1.1| ≤ (1:ℤ) := by rw [abs_le];omega
    have hy : |y.1.2-x.1.2| ≤ (1:ℤ) := by rw [abs_le];omega
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy,by rw [h.2.1];simp⟩
  · rw [h.1];simp only [sub_self,Int.cast_zero,abs_zero,zero_le_one,true_and]
    obtain ⟨j,u|u⟩ := h.2 <;> rw [abs_le] <;> constructor <;> linarith [u.1,u.2]
  · rw [h.1];simp only [sub_self,Int.cast_zero,abs_zero,zero_le_one,true_and]
    rcases h.2 with (u|u)|(u|u)
    all_goals rw [abs_le];constructor <;>
      linarith [Int.floor_le x.2,Int.lt_floor_add_one x.2,Int.le_ceil x.2,Int.ceil_lt_add_one x.2,
        Int.floor_le y.2,Int.lt_floor_add_one y.2,Int.le_ceil y.2,Int.ceil_lt_add_one y.2]

omit [NeZero d] [NeZero J] in
theorem edge_floor (h : FHG.GraphOkT d J Γ) (hs : SmallField f) :
    -(Γ.E:ℝ)/2 ≤ FHG.edgeXT Γ f.vec := by
  unfold FHG.edgeXT
  refine le_trans (b:=∑ _i : Fin Γ.E, -(1/2:ℝ)) (by simp;ring_nf;exact le_rfl)
    (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨a,b,c⟩ := nearby (h.kind i)
  have e {u : ℝ} (i : Fin 3) (lu : |u| ≤ 1) : |u * f.vec i| ≤ 1/6 := by
    rw [abs_mul]
    exact (mul_le_mul lu (hs.2 i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have x := abs_le.mp (e 0 a)
  have y := abs_le.mp (e 1 b)
  have z := abs_le.mp (e 2 c)
  dsimp only
  rcases h.lab i with k|k|k <;> rw [k] <;> push_cast at x y ⊢ <;> linarith

#print axioms edge_floor
end FH.CY.GT
