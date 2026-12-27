/-
Measurability of the continuously averaged probes and their pointwise error bound compared with the sampled grid.
-/
import FH.DT_OccupationAvg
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

def Readable {α : Type} (X : THist → α → ℝ) : Prop :=
  ∀ (x : α) (w : Word) (n : ℕ) (ev : Fin n → FreeEvent),
    Measurable (fun ts => X (tH w ts ev) x)
theorem Seen.read {α : Type} {X : THist → α → ℝ} (h : Seen X) : Readable X :=
  fun x w n ev => ((h w n ev).comp fun f => f x).measb

theorem Readable.band {M : Type} [AddCommGroup M] {X : THist → M → ℝ}
    (h : Readable X) (p : M) (j : ℕ) : Readable (fun y => Mesh.band p j (X y)) := by
  intro x w n ev
  simp only [Mesh.band,Finset.sum_apply,shift]
  exact Finset.measurable_sum _ fun i _ => h _ _ _ _

theorem margin_read (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (p : Bool) :
    Readable (margin m L t p) := by
  intro z w n ev
  have b (i : Fin n) : Measurable (fun ts : Fin n → ℝ => flow m L t p (ts i,ev i) z) := by
    have floor : Measurable (fun x : ℝ => (⌊x⌋ : ℤ)) := Monotone.measurable
      (fun _ _ x => Int.floor_mono x)
    have a : Measurable (fun ts : Fin n → ℝ => (ts i-t)/dt m L) := by fun_prop
    have y : Dm (fun ts : Fin n → ℝ => atom m L t p z (ts i,ev i)) :=
      (Dm.of_countable (floor.comp a)).comp
        (fun x => if (coord m (nbr (src (0,ev i)) p),(x:ZMod L)) = z then Jm p (ev i) else 0)
    have u : Measurable (fun ts : Fin n → ℝ => left m L t (ts i) z.2) := by
      have e : Measurable (fun ts : Fin n → ℝ => rr m t (ts i)) :=
        (rr_meas m t).comp (measurable_pi_apply _)
      unfold left tick
      fun_prop
    exact u.mul ((y.comp (Int.cast (R:=ℝ))).measb)
  simp only [margin,tH2,List.map_map,Function.comp_def]
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (b i).add ih

def corrected (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ)
    (u b : Bool) (h : THist) : Grid m L → ℝ :=
  if u then stream m L t h b else standing P m L t h + err m L t h

theorem read_corrected (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (u b : Bool) :
    Readable (corrected P m L t u b) := by
  cases u
  · intro z w n ev
    have a := margin_read m L t true
    have b' := margin_read m L t false
    exact ((seen_standing P m L t).read z w n ev).add
      (((a z w n ev).sub (a (z + d m L true) w n ev)).add
        ((b' z w n ev).sub (b' (z + d m L false) w n ev)))
  · exact (seen_stream m L t b).read

def block (m L : ℕ) (q : Prism i) (f : Grid m L → ℝ) :=
  patchSum (d m L true) (d m L false) (vert m L) q.1.1.2.val q.1.2.2.val q.2.val f

def avgBoxes (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :=
  block m L q (corrected P m L t q.1.1.1 q.1.2.1 h)
theorem read_avg (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) :
    Readable (avgBoxes P m L t q) :=
  (((read_corrected P m L t q.1.1.1 q.1.2.1).band (vert m L) q.2.val).band
    (d m L false) q.1.2.2.val).band (d m L true) q.1.1.2.val

theorem edge_length (u : Fin (4*2^i+1)) : (u.val:ℝ) ≤ 4*(2:ℝ)^i := by
  exact_mod_cast Nat.le_of_lt_succ u.isLt

theorem block_drift (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (q : Prism i) :
    variation (block m L q (err m L t h)) ≤ 128 * ((2:ℝ)^i)^2 * h.2.length := by
  have v := drift (edge_length q.1.1.2) (edge_length q.1.2.2) (edge_length q.2)
    (d m L true) (d m L false) (vert m L) (margin m L t true h) (margin m L t false h)
  refine v.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (vary_margin _ _ _ _ _) (vary_margin _ _ _ _ _))
    (by positivity)).trans_eq ?_
  ring

theorem correction (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (h : THist) :
    cost P m L t q h ≤ 2 * Mesh.gauge (avgBoxes P m L t q h) (((2:ℝ)^i)^3) +
      256*h.2.length/(2:ℝ)^i := by
  rw [cost,Nat.cast_pow,Nat.cast_ofNat]
  cases e : q.1.1.1
  · have w : avgBoxes P m L t q h = boxes P m L t q h + block m L q (err m L t h) := by
      simp only [avgBoxes,boxes,block,patchSum,corrected,direction,e,Bool.false_eq_true,if_false,band_add]
    rw [w]
    refine (gauge_err (by positivity) _ _).trans (add_le_add_left ?_ _)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (block_drift m L t h q) (by norm_num))
      (by positivity)).trans_eq ?_
    field_simp
    ring
  · have w : avgBoxes P m L t q h = boxes P m L t q h := by
      simp only [avgBoxes,boxes,block,patchSum,corrected,direction,e,if_true]
    rw [w]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (gauge_nn _ _) (by norm_num)) (by positivity)
end Net
end FH.DT
#print axioms FH.DT.Net.read_avg
#print axioms FH.DT.Net.correction

