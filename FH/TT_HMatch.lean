/-
TT: copy of FH.CY_HMatch with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Exact matching at every transported insertion and at all times on the circle.
-/
import FH.TT_HStack
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

abbrev packet (v : Fin n → (Ysy b ε hor d).V) (η : Sl d → Option b.Λ)
    (u : Fin n → ℝ) : (Ysy b ε hor d).Ω := ⟨⟨n,v,η⟩,u⟩

theorem carry_vertex (hD : D.Good) (a : Board d) (j : Fin (n+1))
    (h : stk v η n = η) (i : Fin n) (x : Sl d) :
    heldAt a j v η (advance j i) (a.site x) = stk v η i x := by
  rw [advance_val]
  split
  · rename_i hi;exact carry_left hD a j h x i hi.le
  rename_i hi
  rw [carry_right hD a j v η x _ (by have := partition_at j;omega),Nat.sub_add_cancel (by omega)]

theorem match_all (hD : D.Good) (a : Board d) (c : Fin (J+1)) (j : Fin (n+1))
    (h : Valid true (packet v η u)) (i : Fin n) :
    VertexMatch a.route a.site (packet v η u) (a.move c j v η u) i (advance j i) := by
  have hi : (a.move c j v η u).1.2.1 (advance j i) = a.onVertex (v i) :=
    a.letter_at j v i
  exact ⟨congrArg Prod.fst hi,a.addressed _ _,congrArg (fun p => p.2.1) hi,
    congrArg (fun p => p.2.2) hi,carry_vertex hD a j (v:=v) (η:=η) h.seam i⟩

theorem carry_time (hD : D.Good) (a : Board d) (hs : Slice c j u)
    (hw : Valid true (packet v η u)) {t : ℝ} (ht : 0 ≤ t ∧ t < J) (x : Sl d) :
    stt (a.move c j v η u) (turn c t) (a.site x) = stt (packet v η u) t x := by
  change heldAt a j v η (Nt (spin c j u) (turn c t)) (a.site x) = stk v η (Nt u t) x
  rw [hs.nt ht,position]
  split
  · rename_i hl;exact carry_left hD a j hw.seam _ _ (hs.low hl)
  rename_i hr
  have h := hs.high (not_lt.mp hr)
  rw [carry_right hD a j v η x _ (by have := partition_at j;have := Nt_bound u t;omega),
    Nat.sub_add_cancel h]

theorem good_fail (hw : Valid true ω) (i : ℕ) (x : Sl d) (l : b.Λ)
    (h : stk ω.1.2.1 ω.1.2.2 i x = some l) :
    𝐘.succ l = false := by
  induction i with
  | zero => exact hw.fail _ _ h
  | succ i ih =>
    simp only [stk] at h
    split at h
    · split at h
      · unfold mask at h
        split at h
        · contradiction
        rename_i hs
        rw [← Option.some.inj h]
        exact Bool.eq_false_iff.mpr hs
      exact ih h
    exact ih h

#print axioms match_all
#print axioms carry_time
end FH.CY.GT
