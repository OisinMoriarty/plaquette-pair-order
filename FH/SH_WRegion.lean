/-
  Half-open space-time boxes of a grid division are disjoint and included in the parent. The spatial coordinates carry the half-site offset.
-/
import FH.SH_WBound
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
variable {U : Box} {z : V3}

def region (Q : Box) : Set V3 :=
  Set.Ico (x0 Q) (x1 Q) ×ˢ (Set.Ico (y0 Q) (y1 Q) ×ˢ Set.Ico Q.t0 Q.t1)

def project (z : V3) : Site := (⌊z.1 + 1/2⌋,⌊z.2.1 + 1/2⌋)

theorem cast_cell {x : ℝ} {a : ℤ} {m : ℕ} :
    x ∈ Set.Ico ((a:ℝ)-1/2) (a + m - 1/2) ↔ ⌊x + 1/2⌋ ∈ Finset.Ico a (a + m) := by
  rw [Finset.mem_Ico,Int.le_floor,Int.floor_lt,Set.mem_Ico]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith

theorem region_iff :
    z ∈ region Q ↔ project z ∈ Q.sites ∧ Q.t0 ≤ z.2.2 ∧ z.2.2 < Q.t1 := by
  change _ ↔ project z ∈ Finset.Ico Q.x1 (Q.x1+Q.L1) ×ˢ Finset.Ico Q.x2 (Q.x2+Q.L2) ∧ _
  simp only [region,x0,x1,y0,y1,Set.mem_prod,cast_cell,Finset.mem_product,project]
  rw [Set.mem_Ico]
  tauto

theorem region_meas (Q : Box) : MeasurableSet (region Q) :=
  measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)

theorem region_vol (Q : Box) : volume (region Q) = er Q.vol := by
  rw [region,vol3,Real.volume_Ico,Real.volume_Ico,Real.volume_Ico,
    show x1 Q - x0 Q = Q.L1 by unfold x1 x0;ring,
    show y1 Q - y0 Q = Q.L2 by unfold y1 y0;ring,
    show Q.t1 - Q.t0 = Q.len by unfold Box.t1;ring,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold Box.vol;congr 1;ring

theorem region_sub_set (Q : Box) : region Q ⊆ Q.set :=
  fun _ h => ⟨h.1.1,h.1.2.le,h.2.1.1,h.2.1.2.le,h.2.2.1,h.2.2.2.le⟩

theorem region_sub (h : U.sites ⊆ Q.sites ∧ Q.t0 ≤ U.t0 ∧ U.t1 ≤ Q.t1) :
    region U ⊆ region Q := by
  intro z hz
  obtain ⟨hx,ht,hu⟩ := region_iff.mp hz
  exact region_iff.mpr ⟨h.1 hx,h.2.1.trans ht,hu.trans_le h.2.2⟩

theorem Panel.sep (p : Panel Q u) :
    (p.I : Set Ix).PairwiseDisjoint fun i => region (p.B i) := by
  intro i hi j hj hne
  refine Set.disjoint_left.mpr fun z h h' => hne ?_
  obtain ⟨hx,ht,hu⟩ := region_iff.mp h
  obtain ⟨hx',ht',hu'⟩ := region_iff.mp h'
  obtain ⟨t,hl,hr⟩ := exists_between (lt_min hu hu')
  exact p.dv.dis i hi j hj _ t hx ⟨ht.trans_lt hl,(lt_min_iff.mp hr).1⟩
    hx' ⟨ht'.trans_lt hl,(lt_min_iff.mp hr).2⟩

#print axioms region_iff
#print axioms region_vol
#print axioms Panel.sep
end FH.QG.SH.MF
