/-
Directed time segments from the lower face to the upper face or any interior cut.
-/
import FH.CY_TRun
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

def Segment (a b s : ℝ) := if a < b then a < s ∧ s < b else a < s ∨ s < b

theorem segment_trans {a b s : ℝ} (h : Segment a b t) (k : Segment a t s) : Segment a b s := by
  unfold Segment at *
  split_ifs at * <;> grind

theorem in_segment (l : Q.len < J) (a : 0 < t) (b : t < J) :
    inT Q J t ↔ Segment (md J Q.t0) (mdR J Q.t1) t := by
  rw [inT_iff Q l a b,Segment]
  rcases arc (J:=J) Q l with ⟨q,r⟩ | ⟨q,r⟩
  · rw [if_neg r,if_pos (show md J Q.t0 < mdR J Q.t1 by linarith [Q.hlen])]
  rw [if_pos r,if_neg (show ¬ md J Q.t0 < mdR J Q.t1 by linarith)]

theorem wrap (l : Q.len < J) (h : mdR J Q.t1 ≤ md J Q.t0) : inT Q J 0 := by
  rcases arc (J:=J) Q l with ⟨q,_⟩ | ⟨_,r⟩
  · linarith [Q.hlen]
  exact r

theorem tick_arc {s : ℝ} (l : Q.len < J) (hs : inT Q J s) (hne : t ≠ s) :
    tick Q J t s = if Segment (md J Q.t0) s t then 1 else 0 := by
  have no : s ≠ md J Q.t0 := fun e => base_out l (e ▸ hs)
  unfold tick Segment
  rw [if_pos hs]
  split_ifs <;> first | norm_num;done | grind

omit [NeZero J] in
theorem moment_cut (i : ∀ a, ω.2 a ≠ t) :
    vm ω x t = vl ω x t := by
  by_cases z : ∃ a, ω.2 a < t ∧ R6.At ω x a
  · obtain ⟨a,p,q,r⟩ := last_ex (· < t) z
    rw [vm_last p q r,vl_last p.le q fun j hj h => r j (lt_of_le_of_ne hj (i j)) h]
  push_neg at z
  rw [vm_none z, vl_none fun j hj => z j (lt_of_le_of_ne hj (i j))]

#print axioms tick_arc
end FH.CY
