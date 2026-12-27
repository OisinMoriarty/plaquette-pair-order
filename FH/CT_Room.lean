import FH.CT_Events
import FH.CT_Push
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


structure Room (a : Gate d J e K) (b : SBas D) (ε : ℝ) (hor : Bool)
    (ω : (Ysy b ε hor d).Ω) : Prop where
  hd : D.Good
  v : Valid true ω
  s : ω.2 ∈ Simp ω.1.1 J
  f : foot 1 J ω ⊆ a.nodes.X

lemma slab {u : ℝ} {j : Fin J} (hj : j ∈ a.clk.X) :
    u + a.k ∈ slabS 1 (a.clk.u j) ↔ u ∈ slabS 1 j := by
  have e : ((a.clk.u j).val : ℝ) = j.val + (a.k : ℝ) := by exact_mod_cast a.time _ hj
  simp only [slabS,Set.mem_Ico,mul_one,e]
  constructor <;> intro h <;> constructor <;> linarith

lemma slide {u : ℝ} (hu : 0 ≤ u) (hJ : u < J) (hj : tj J ⌊u⌋ ∈ a.clk.X) :
    0 < u + a.k ∧ u + a.k < K ∧ tj K ⌊u + a.k⌋ = a.clk.u (tj J ⌊u⌋) := by
  have hs := (slab hj).2 (cut_slab hu hJ)
  refine ⟨?_,?_,cut_back hs⟩
  · have g : (0:ℝ) < (a.clk.u (tj J ⌊u⌋)).val := by exact_mod_cast (a.int' _ (a.clk.forth _ hj)).1
    simpa only [mul_one] using g.trans_le (by simpa only [mul_one] using hs.1)
  · have g : ((a.clk.u (tj J ⌊u⌋)).val : ℝ) + 1 < K := by exact_mod_cast (a.int' _ (a.clk.forth _ hj)).2
    exact lt_trans (by simpa only [mul_one] using hs.2) g

namespace Room
variable (h : Room a b ε hor ω)
include h
lemma spot (i : Fin ω.1.1) :
    (Y₁).X (ω.1.2.1 i).1 ⊆ a.xy.fr.X ∧ tj J ⌊ω.2 i⌋ ∈ a.clk.X := by
  have L : ∀ x ∈ (Y₁).X (ω.1.2.1 i).1, x ∈ a.xy.fr.X ∧ tj J ⌊ω.2 i⌋ ∈ a.clk.X := by
    intro x hx
    exact a.mem.mp (h.f (footprint.mpr <| .inl ⟨i,hx,cut_slab (h.s.1 i).1.le (h.s.1 i).2⟩))
  obtain ⟨x,hx⟩ := Gate.nonempty D (ω.1.2.1 i).1
  exact ⟨fun _ hx => (L _ hx).1,(L _ hx).2⟩

lemma base (x : Sl d) : ω.1.2.2 x = none := by
  have n : Nt ω.2 0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.2 fun i _ => (h.s.1 i).1.not_ge)
  by_contra ne
  have g : stt ω 0 x ≠ none := by rwa [stt,n,stk]
  have hp := foot_of b ε hor (J:=J) (le_refl 0) (Nat.cast_pos.mpr (NeZero.pos J)) g
  have hi := (a.int _ (a.mem.1 (h.f hp)).2).1
  change 0 < ((⌊(0:ℝ)⌋ % J).toNat) at hi
  simp at hi

end Room
end Gate

#print axioms Gate.Room.spot
#print axioms Gate.Room.base
end FH.CT
