/-
A measurable finite envelope for the directed gauges, indexed by the axis and the three integer side lengths.
-/
import FH.DT_Coats
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

abbrev Prism (i : ℕ) := ((Bool × Fin (4*2^i+1)) × (Bool × Fin (4*2^i+1))) × Fin (4*2^i+1)

theorem prism_entropy (hσ : 0 < P.σ) (hi : i ≤ Nat.log 2 m) : Entropy P m i 25 (Prism i) := by
  have a : Entropy P m i 5 (Fin (4*2^i+1)) := by
    apply entropy_bound
    rw [Fintype.card_fin]
    push_cast
    have u : (2:ℝ)^i ≤ m := by exact_mod_cast size_le hi
    linarith [size_one i,fee_side hσ (m:=m) i]
  simpa only [show (20:ℝ)+5=25 by norm_num] using (hue_entropy hσ hi).product a

def direction (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (u b : Bool)
    (h : THist) : Grid m L → ℝ :=
  if u then stream m L t h b else standing P m L t h

def boxes (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :=
  band (d m L true) q.1.1.2.val (band (d m L false) q.1.2.2.val
    (band (vert m L) q.2.val (direction P m L t q.1.1.1 q.1.2.1 h)))

def cost (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :=
  gauge (boxes P m L t q h) ((((2:ℕ)^i:ℕ):ℝ)^3)

def outer (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) (h : THist) :=
  Finset.univ.sup' Finset.univ_nonempty fun q : Prism i => cost P m L t q h

theorem seen_boxes (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) :
    Seen (boxes P m L t q) := by
  have u : Seen (direction P m L t q.1.1.1 q.1.2.1) := by
    unfold direction
    cases q.1.1.1 <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact seen_standing P _ _ _
    · exact seen_stream _ _ _ _
  exact u.use fun v => band (d m L true) q.1.1.2.val (band (d m L false) q.1.2.2.val
    (band (vert m L) q.2.val v))

theorem seen_cost (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) :
    Seen (cost P m L t q) :=
  (seen_boxes P m L t q).use fun v => gauge v ((((2:ℕ)^i:ℕ):ℝ)^3)

theorem seen_outer (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) :
    Seen (outer P m L t i) := by
  have v : Seen (fun h (q : Prism i) => cost P m L t q h) := seen_pi (seen_cost _ _ _ _)
  exact v.use (fun f => Finset.univ.sup' Finset.univ_nonempty f)

theorem cost_le (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :
    cost P m L t q h ≤ outer P m L t i h :=
  Finset.le_sup' (fun q : Prism i => cost P m L t q h) (Finset.mem_univ q)

theorem outer_nn (h : THist) : 0 ≤ outer P m L t i h :=
  le_trans (b:=cost P m L t (default : Prism i) h)
    (Finset.sum_nonneg fun x _ => le_min (sq_nonneg _) (abs_nonneg _)) (cost_le _ _ _ _ _ _)

theorem outer_bound (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (N : ℕ) :
    Packed P m L t h N (fun i => outer P m L t i h) := by
  intro i _
  have x (u b : Bool) : Pack (d m L true) (d m L false) (vert m L)
      (direction P m L t u b h) (2^i) (outer P m L t i h) := by
    intro a c k ha hc hk
    let q : Prism i := (((u,⟨a,Nat.lt_succ_of_le ha⟩),(b,⟨c,Nat.lt_succ_of_le hc⟩)),⟨k,Nat.lt_succ_of_le hk⟩)
    exact cost_le P m L t q h
  exact ⟨outer_nn h, x true true,x true false,x false false⟩
end Net
end FH.DT
#print axioms FH.DT.Net.outer_bound
#print axioms FH.DT.Net.seen_outer

