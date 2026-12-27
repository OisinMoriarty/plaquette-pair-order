/-
Exact contraction of the vertical current probe into a bounded, measurable field on sites and physical time. The time bin normalization divides the coefficient by m/L.
-/
import FH.DT_PullTime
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

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

def centerN (P : Params) (m : ℕ) (h : THist) (x : Site) (u : ℝ) : ℝ :=
  (h.word m u x).n - P.ν

theorem center_meas (P : Params) (m : ℕ) (h : THist) (x : Site) :
    Measurable (centerN P m h x) := by
  have u := word_meas h.1 (h.timed m) {x}
  simp only [count,Finset.sum_singleton] at u
  exact u.sub measurable_const

theorem center_le (hν : |P.ν| ≤ 6) (m : ℕ) (h : THist) (x : Site) (u : ℝ) :
    |centerN P m h x u| ≤ 8 := by
  obtain ⟨a,b⟩ := n_rng (h.word m u x)
  have l : 0 ≤ ((h.word m u x).n:ℝ) := by exact_mod_cast a
  have r : ((h.word m u x).n:ℝ) ≤ 2 := by exact_mod_cast b
  unfold centerN
  rw [abs_le] at hν ⊢
  constructor <;> linarith

theorem slot_meas_real (m L : ℕ) (t : ℝ) (C : ZMod L → ℝ) :
    Measurable (fun u => C (slot m L t u)) := by
  have fl : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  have a : Measurable (fun u : ℝ => (u-t)/dt m L) := by fun_prop
  exact (measurable_of_countable (fun y : ℤ => C (y:ZMod L))).comp (fl.comp a)

theorem slot_ii (hν : |P.ν| ≤ 6) {C : ZMod L → ℝ} (v : ∀ k, |C k| ≤ 216)
    (m : ℕ) (t : ℝ) (h : THist) (x : Site) (a b : ℝ) :
    IntervalIntegrable (fun u => C (slot m L t u) * centerN P m h x u) volume a b := by
  refine (intervalIntegrable_const (c:=(216*8:ℝ))).mono_fun
    ((slot_meas_real _ _ _ _).mul (center_meas _ _ _ _)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul (v _) (center_le hν m h x y) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

def layer (P : Params) (t : ℝ) (q : Prism i) (c : Colors i)
    (α : boxRoots m L i c → ℝ) (h : THist) (x : Site) (u : ℝ) : ℝ :=
  coeff q c α (coord m x,slot m L t u) / dt m L * centerN P m h x u

theorem scaled_coeff (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hα : ∀ z, |α z| ≤ 1) (q : Prism i) (g : Grid m L) :
    |coeff q c α g / dt m L| ≤ 216 := by
  rw [abs_div,abs_of_pos b.pos]
  exact (div_le_self (abs_nonneg _) b.one).trans (coeff_bound a.size b.size hα _ _)

theorem layer_le (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (q : Prism i) (h : THist) (x : Site) (u : ℝ) :
    layer P t q c α h x u ≤ 2000 := by
  refine (le_abs_self _).trans ?_
  rw [layer,abs_mul]
  exact (mul_le_mul (scaled_coeff a b hα q _) (center_le hν m h x u)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem layer_int (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (q : Prism i)
    (h : THist) (x : Site) (Q : Box) :
    IntegrableOn (layer P t q c α h x) (Set.Ioo Q.t0 Q.t1) := by
  have e : Q.t0 ≤ Q.t1 := le_add_of_nonneg_right Q.hlen.le
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le e).1 ?_
  exact slot_ii hν (C:=fun k => coeff q c α (coord m x,k)/dt m L)
    (fun k => scaled_coeff a b hα q _) _ _ _ _ _ _

theorem sum_xy (m : ℕ) [NeZero m] (F : Site → ℝ) :
    ∑ x : XY m, F (origin x) = ∑ x ∈ (FHG.tbox m m).sites, F x := by
  refine Finset.sum_nbij' origin (coord m) (fun p _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun p _ => coord_origin p)
    (fun x hx => (origin_coord _).trans (bx_red hx)) (fun _ _ => rfl)
  have g := red_bx (NeZero.pos m) (origin p)
  rw [← origin_coord,coord_origin] at g
  exact g

theorem vertical_law (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hν : |P.ν| ≤ 6) (hα : ∀ z, |α z| ≤ 1) (ho : q.1.1.1 = false)
    (h : THist) :
    lawX P t q c α h =
      ∑ x ∈ (FHG.tbox m m).sites, ∫ u in Set.Ioo 0 (m:ℝ), layer P t q c α h x u := by
  rw [lawX_sum,ho,Fintype.sum_prod_type,← sum_xy]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold layer
  simp only [coord_origin]
  exact pull_time b.shift (centerN P m h (origin x)) (fun k => coeff q c α (x,k))
    (slot_ii hν (C:=fun k => coeff q c α (x,k))
      (fun k => coeff_bound a.size b.size hα q _) m t h (origin x))

end Oct
end FH.DT
#print axioms FH.DT.Oct.vertical_law
#print axioms FH.DT.Oct.layer_int

