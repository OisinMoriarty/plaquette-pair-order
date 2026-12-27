/-
Disjoint reserved refined-cell balls imply disjoint full cubes on every sheet of the cover.
-/
import FH.CY_GAnchor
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

theorem reserve {a y : V3} {c : ℤ × ℤ × ℤ}
    (hy : y ∈ FHG.shV d J c (FHG.Q3 (inside d J a) r)) {z : RC d J}
    (hz : dP d J (pos z) y ≤ 1/2) : z ∈ Bl a r := by
  let u := translateV d J (inside d J a) c
  have h : y ∈ FHG.Q3 u r := by
    change |(y.1 - _)-_| ≤ _ ∧ |(y.2.1 - _)-_| ≤ _ ∧ |(y.2.2 - _)-_| ≤ _ at hy
    change |y.1 - (_+_)| ≤ _ ∧ |y.2.1 - (_+_)| ≤ _ ∧ |y.2.2 - (_+_)| ≤ _
    simpa only [sub_add_eq_sub_sub,sub_right_comm] using hy
  have hm : dP d J y u ≤ r :=
    max_le ((cdf_le dpos _).trans h.1)
      (max_le ((cdf_le dpos _).trans h.2.1) ((cdf_le dpos _).trans h.2.2))
  have h1 := dP_tri (d:=d) (J:=J) (pos z) y u
  have h2 := dP_tri (d:=d) (J:=J) (pos z) u a
  have h3 : dP d J u a ≤ 0 := over_zero _ _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩

theorem remote {a b : V3} (h : Disjoint (Bl (d:=d) (J:=J) a r) (Bl b u))
    (c : ℤ × ℤ × ℤ) :
    Disjoint (FHG.Q3 (inside d J a) r) (FHG.shV d J c (FHG.Q3 (inside d J b) u)) := by
  refine Set.disjoint_left.mpr fun y hy hw => ?_
  obtain ⟨z,hz⟩ := nearest d J y
  have h0 : y ∈ FHG.shV d J 0 (FHG.Q3 (inside d J a) r) := by simpa [FHG.shV] using hy
  exact Finset.disjoint_left.mp h (reserve h0 hz) (reserve hw hz)

theorem far_zero {d : ℕ} {x a : ℝ} {k : ℤ} (hs : 2*r < d)
    (h : |x-a| ≤ r) (h' : |x-k*d-a| ≤ r) : k = 0 := by
  have u := abs_le.mp h
  have v := abs_le.mp h'
  rcases lt_trichotomy k 0 with l|l|l
  · have u : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d)]
  · exact l
  · have u : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d)]

omit [NeZero d] [NeZero J] in
theorem embedded (a : V3) (h : 0 < r) (q : 200*r ≤ min (d:ℝ) J)
    (c : ℤ × ℤ × ℤ) (hc : c ≠ 0) :
    Disjoint (FHG.Q3 a (16*r)) (FHG.shV d J c (FHG.Q3 a (16*r))) := by
  refine Set.disjoint_left.mpr fun y hy hw => hc ?_
  have hd : 2*(16*r) < d := by linarith [(le_min_iff.mp q).1]
  have hj : 2*(16*r) < J := by linarith [(le_min_iff.mp q).2]
  exact Prod.ext (far_zero hd hy.1 hw.1)
    (Prod.ext (far_zero hd hy.2.1 hw.2.1) (far_zero hj hy.2.2 hw.2.2))

#print axioms remote
end FH.CY.GT
