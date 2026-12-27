/-
  A dyadic block that meets both a tilt box and its complement is covered by a bounded enlargement of its six face rectangles.
-/
import FH.SH_WVolume
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {U : Box}

def wide (Q : Box) (u : ℝ) := (Q.L1:ℝ) + Q.L2 + Q.len + u

def skin (Q : Box) (n : ℕ) := ⋃ f, slab Q (wide Q (mesh n)) (mesh n) f

theorem spanI_meas (a r : ℝ) : MeasurableSet (spanI a r) :=
  (isClosed_le (continuous_id.sub (continuous_const (y:=a))).abs continuous_const).measurableSet

theorem skin_meas (Q : Box) (n : ℕ) : MeasurableSet (skin Q n) := by
  unfold skin
  refine MeasurableSet.iUnion fun f => ?_
  cases f <;> exact (spanI_meas _ _).prod ((spanI_meas _ _).prod (spanI_meas _ _))

theorem skin_vol (U Q : Box) (n : ℕ) : inVol (skin Q n) U ≤ 1228800*(mesh n:ℝ)*(wide Q (mesh n))^2 := by
  have hw : 0 ≤ wide Q (mesh n) := by have := Q.hlen;unfold wide;positivity
  exact inVol_le (vol_slabs Q hw (Nat.cast_nonneg _)) (by positivity) U

private theorem stripe {a b c d r v x y z : ℝ}
    (h : d - c ≤ 2*r) (hv : b-a + r ≤ v) (ha : z ∈ Set.Ico a b)
    (hx : x ∈ Set.Ico c d) (hy : y ∈ Set.Ico c d) (hz : z ∈ Set.Ico c d) :
    x ∈ spanI a (20*v) ∧ (y < a → x ∈ spanI a (64*r)) ∧
      (b ≤ y → x ∈ spanI b (64*r)) := by
  simp only [Set.mem_Ico] at ha hx hy hz
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,fun _ => ⟨by linarith,by linarith⟩,
    fun _ => ⟨by linarith,by linarith⟩⟩

theorem skin_cover (h : Block U (mesh n)) (hi : (region U ∩ region Q).Nonempty)
    (ho : ¬region U ⊆ region Q) :
    region U ⊆ skin Q n := by
  intro x hx
  obtain ⟨z,hz,hz'⟩ := hi
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp ho
  have t := Q.hlen
  have e : (0:ℝ) ≤ Q.L1 := by positivity
  have e' : (0:ℝ) ≤ Q.L2 := by positivity
  have s₁ := stripe (r:=mesh n) (v:=wide Q (mesh n))
    (by unfold x1 x0;linarith [h.up.1]) (by unfold wide x1 x0;linarith) hz'.1 hx.1 hy.1 hz.1
  have s₂ := stripe (r:=mesh n) (v:=wide Q (mesh n))
    (by unfold y1 y0;linarith [h.up.2.1]) (by unfold wide y1 y0;linarith)
    hz'.2.1 hx.2.1 hy.2.1 hz.2.1
  have s₃ := stripe (r:=mesh n) (v:=wide Q (mesh n))
    (by unfold Box.t1;linarith [h.up.2.2]) (by unfold wide Box.t1;linarith)
    hz'.2.2 hx.2.2 hy.2.2 hz.2.2
  by_cases h1 : y.1 < x0 Q
  · exact Set.mem_iUnion.mpr ⟨.x1lo,s₁.2.1 h1,s₂.1,s₃.1⟩
  by_cases h2 : x1 Q ≤ y.1
  · exact Set.mem_iUnion.mpr ⟨.x1hi,s₁.2.2 h2,s₂.1,s₃.1⟩
  by_cases h3 : y.2.1 < y0 Q
  · exact Set.mem_iUnion.mpr ⟨.x2lo,s₁.1,s₂.2.1 h3,s₃.1⟩
  by_cases h4 : y1 Q ≤ y.2.1
  · exact Set.mem_iUnion.mpr ⟨.x2hi,s₁.1,s₂.2.2 h4,s₃.1⟩
  by_cases h5 : y.2.2 < Q.t0
  · exact Set.mem_iUnion.mpr ⟨.tlo,s₁.1,s₂.1,s₃.2.1 h5⟩
  by_cases h6 : Q.t1 ≤ y.2.2
  · exact Set.mem_iUnion.mpr ⟨.thi,s₁.1,s₂.1,s₃.2.2 h6⟩
  exact (hy' ⟨⟨le_of_not_gt h1,lt_of_not_ge h2⟩,⟨le_of_not_gt h3,lt_of_not_ge h4⟩,
    le_of_not_gt h5,lt_of_not_ge h6⟩).elim

#print axioms skin_cover
#print axioms skin_vol
end FH.QG.SH.MF
