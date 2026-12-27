/-
  An index for each retained flag, using rounded spatial points and time strictly inside the reserve.
-/
import FH.SH_MFixedCut
import FH.F8_Bare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}

def floorSite (x : V3) : Site := (⌊x.1⌋,⌊x.2.1⌋)

theorem interior {Q : Box} (hr : 1 ≤ F.r) (hd : Q.deep F.x (16 * F.r)) :
    floorSite F.x ∈ Q.sites ∧ Q.t0 < F.x.2.2 ∧ F.x.2.2 < Q.t1 := by
  have h1 : (F.x.1-1,F.x.2.1-1,F.x.2.2-1) ∈ Q3 F.x (16*F.r) := by
    simp only [Q3,Set.mem_setOf_eq,abs_le]
    constructor <;> repeat' first | constructor | linarith
  have h2 : (F.x.1+1,F.x.2.1+1,F.x.2.2+1) ∈ Q3 F.x (16*F.r) := by
    simp only [Q3,Set.mem_setOf_eq,abs_le]
    constructor <;> repeat' first | constructor | linarith
  obtain ⟨a,_,b,_,d₁,_⟩ := hd h1
  obtain ⟨_,a',_,b',_,d₂⟩ := hd h2
  dsimp only at a b d₁ a' b' d₂
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,
    Finset.mem_Ico.mpr ⟨?_,?_⟩⟩,by linarith,by linarith⟩
  · exact Int.le_floor.mpr (by linarith)
  · exact Int.floor_lt.mpr (by push_cast; linarith)
  · exact Int.le_floor.mpr (by linarith)
  · exact Int.floor_lt.mpr (by push_cast; linarith)

def keep (P : Params) (u : ℝ) (Q : Box) (F : Flag) :=
  F.r ≤ u / P.K ∧ Q.deep F.x (16 * F.r)

theorem keep_unique (D : Dv I B Q S) (hr : 1 ≤ F.r)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (h : keep P u (B i) F) (h' : keep P u (B j) F) :
    i = j := by
  obtain ⟨a,b⟩ := interior hr h.2
  obtain ⟨d₁,d₂⟩ := interior hr h'.2
  exact D.dis i hi j hj _ _ a b d₁ d₂

theorem touches (D : Dv I B Q S) (hr : 1 ≤ F.r) (hd : Q.deep F.x (16 * F.r)) :
    ∃ i ∈ I, ∃ z ∈ (B i).set, z ∈ Q3 F.x 1 := by
  obtain ⟨hs,hl,hu⟩ := interior hr hd
  obtain ⟨t,ht,h',he⟩ := off D.cnt
    (show F.x.2.2 < min Q.t1 (F.x.2.2 + 1) from lt_min hu (by linarith))
  obtain ⟨i,hi,hx,a,b⟩ := D.cov _ hs t (hl.trans ht) (lt_min_iff.mp h').1 he
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx
  rw [Finset.mem_Ico] at h1 h2
  have a₁ : (B i).x1 ≤ ⌊F.x.1⌋ := h1.1
  have a₂ : ⌊F.x.1⌋ < (B i).x1 + (B i).L1 := h1.2
  have b₁ : (B i).x2 ≤ ⌊F.x.2.1⌋ := h2.1
  have b₂ : ⌊F.x.2.1⌋ < (B i).x2 + (B i).L2 := h2.2
  have c₁ : (⌊F.x.1⌋ : ℝ) + 1 ≤ (B i).x1 + (B i).L1 := by exact_mod_cast (show ⌊F.x.1⌋ + 1 ≤ (B i).x1 + (B i).L1 by omega)
  have c₂ : (⌊F.x.2.1⌋ : ℝ) + 1 ≤ (B i).x2 + (B i).L2 := by exact_mod_cast (show ⌊F.x.2.1⌋ + 1 ≤ (B i).x2 + (B i).L2 by omega)
  refine ⟨i,hi,((⌊F.x.1⌋:ℝ),(⌊F.x.2.1⌋:ℝ),t),?_,?_⟩
  · simp only [Box.set,Set.mem_setOf_eq]
    refine ⟨?_,by linarith,?_,by linarith,a.le,b.le⟩
    · have : ((B i).x1:ℝ) ≤ ⌊F.x.1⌋ := by exact_mod_cast a₁
      linarith
    · have : ((B i).x2:ℝ) ≤ ⌊F.x.2.1⌋ := by exact_mod_cast b₁
      linarith
  · simp only [Q3,Set.mem_setOf_eq,abs_le]
    have := (lt_min_iff.mp h').2
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,by linarith,by linarith⟩ <;>
      linarith [Int.floor_le F.x.1,Int.floor_le F.x.2.1,
        Int.lt_floor_add_one F.x.1,Int.lt_floor_add_one F.x.2.1]

#print axioms keep_unique
#print axioms touches
end FH.QG.SH.MF
