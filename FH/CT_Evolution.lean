import FH.CT_Stamp
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}

variable {η : Hs d} {η' : Hs e} {x : Pl d} {y : Pl e} {b t k : ℝ}


lemma stamp_vl (hc : Can J η) (hc' : Can K η') (hb : b ≤ t)
    (h₀ : vl η x b = vl η' y (b+k))
    (h : ∀ s, b < s → s ≤ t → ∀ l, Stamp η x s l ↔ Stamp η' y (s+k) l) :
    vl η x t = vl η' y (t+k) := by
  have end' : ∀ s, b ≤ s → s ≤ t →
      (∀ j, s < η.2 j → η.2 j ≤ t → ¬ R6.At η x j) →
      vl η' y (t+k) = vl η' y (s+k) := by
    intro s l u last
    refine vl_after (by linarith) ?_
    intro i p q m
    obtain ⟨j,f,g,_⟩ := (h (η'.2 i-k) (by linarith) (by linarith) _).2
      ⟨i,by ring,m,rfl⟩
    exact last j (by linarith) (by linarith) g
  by_cases u : ∃ i, (b < η.2 i ∧ η.2 i ≤ t) ∧ R6.At η x i
  · obtain ⟨i,⟨p,q⟩,m,last⟩ := last_ex (fun s => b < s ∧ s ≤ t) u
    have mx : ∀ j, η.2 i < η.2 j → η.2 j ≤ t → ¬ R6.At η x j :=
      fun j v w z => (can_le hc (last j ⟨p.trans v,w⟩ z)).not_gt v
    obtain ⟨i',eq,m',out⟩ := (h _ p q _).1 ⟨i,rfl,m,rfl⟩
    rw [vl_after q mx,end' _ p.le q mx,← eq,vl_at hc m,vl_at hc' m',out]
  · push_neg at u
    have mx : ∀ j, b < η.2 j → η.2 j ≤ t → ¬ R6.At η x j :=
      fun j v w z => u j ⟨v,w⟩ z
    rw [vl_after hb mx,end' b le_rfl hb mx,h₀]

lemma vm_transfer (hb : b < t)
    (hv : ∀ s, b < s → s < t → vl η x s = vl η' y (s+k)) :
    vm η x t = vm η' y (t+k) := by
  obtain ⟨q,v,w,p,p'⟩ := gap (fun i => -η.2 i) (fun i => k-η'.2 i)
    (show -t < -b by linarith)
  let s := (t-q)/2
  have l : b < s := by unfold s; linarith
  have r : s < t := by unfold s; linarith
  rw [vm_eq_vl r ?_,vm_eq_vl (show s+k<t+k by linarith) ?_,hv _ l r]
  · intro i h u _
    have := p' i (by linarith)
    unfold s at h; linarith
  · intro i h u _
    have := p i (by linarith)
    unfold s at h; linarith

end Tile
#print axioms Tile.stamp_vl
#print axioms Tile.vm_transfer
end FH.CT
