/-
Each mesh point belongs to at most one selected prism. The multiplicity from repeat wrapping is kept, including on the coarsest scales.
-/
import FH.DT_Interfaces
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

def mult (q : Prism i) (z g : Grid m L) : ℕ :=
  hits z.1.1 g.1.1 (widthX q) * hits z.1.2 g.1.2 (widthY q) * hits z.2 g.2 (widthT q)

def coeff (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ) (g : Grid m L) : ℝ :=
  ∑ z, α z * (mult q z.1 g:ℝ)

theorem shades (z : boxRoots m L i c) :
    ink i z.1.1.1 = c.1.1 ∧ ink i z.1.1.2 = c.1.2 ∧ ink i z.1.2 = c.2 := by
  have e : color i z.1 = c := (Finset.mem_filter.1 z.2).2
  exact ⟨congrArg (fun c => c.1.1) e,congrArg (fun c => c.1.2) e,congrArg Prod.snd e⟩

theorem single_prism (a : mult q z.1 g ≠ 0) (b : mult q z'.1 g ≠ 0) : z = z' := by
  simp only [mult,ne_eq,mul_eq_zero,not_or] at a b
  obtain ⟨x,y,t⟩ := shades z
  obtain ⟨x',y',t'⟩ := shades z'
  refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact unique_hit (dimX q) (x.trans x'.symm) a.1.1 b.1.1
  · exact unique_hit (dimY q) (y.trans y'.symm) a.1.2 b.1.2
  · exact unique_hit (dimT q) (t.trans t'.symm) a.2 b.2

theorem mult_bound (a : 2^i ≤ m) (b : 2^i ≤ L) (q : Prism i) (z g : Grid m L) :
    mult q z g ≤ 216 :=
  Nat.mul_le_mul (Nat.mul_le_mul
    (copy_bound ((dimX q).trans (Nat.mul_le_mul_left _ a)) _ _)
    (copy_bound ((dimY q).trans (Nat.mul_le_mul_left _ a)) _ _))
    (copy_bound ((dimT q).trans (Nat.mul_le_mul_left _ b)) _ _)

theorem mult_one (a : 4*2^i ≤ m) (b : 4*2^i ≤ L) (q : Prism i) (z g : Grid m L) :
    mult q z g ≤ 1 :=
  Nat.mul_le_mul (Nat.mul_le_mul (no_repeat ((dimX q).trans a) _ _)
    (no_repeat ((dimY q).trans a) _ _)) (no_repeat ((dimT q).trans b) _ _)

theorem coeff_one (α : boxRoots m L i c → ℝ) (a : mult q z.1 g ≠ 0) :
    coeff q c α g = α z * mult q z.1 g := by
  unfold coeff
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  intro z' _ h
  rw [show mult q z'.1 g = 0 from by_contra (fun e => h (single_prism e a)),Nat.cast_zero,mul_zero]

theorem coeff_zero (α : boxRoots m L i c → ℝ)
    (a : ∀ z : boxRoots m L i c, mult q z.1 g = 0) :
    coeff q c α g = 0 := by simp [coeff,a]

theorem coeff_bound (a : 2^i ≤ m) (b : 2^i ≤ L)
    (hα : ∀ z, |α z| ≤ 1) (q : Prism i) (g : Grid m L) :
    |coeff q c α g| ≤ 216 := by
  by_cases u : ∀ z : boxRoots m L i c, mult q z.1 g = 0
  · rw [coeff_zero α u,abs_zero]; norm_num
  push_neg at u
  obtain ⟨z,x⟩ := u
  rw [coeff_one α x,abs_mul,Nat.abs_cast]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (hα z)).trans
    (by exact_mod_cast mult_bound a b q z.1 g)

theorem coeff_sq (α : boxRoots m L i c → ℝ) (q : Prism i) (g : Grid m L) :
    (coeff q c α g)^2 = ∑ z, (α z)^2 * (mult q z.1 g:ℝ)^2 := by
  by_cases u : ∀ z : boxRoots m L i c, mult q z.1 g = 0
  · rw [coeff_zero α u]
    simp [u]
  push_neg at u
  obtain ⟨z,x⟩ := u
  rw [coeff_one α x,mul_pow,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  intro z' _ h
  rw [show mult q z'.1 g = 0 from by_contra (fun e => h (single_prism e x))]
  simp

def tag (m L : ℕ) (t : ℝ) (u : Spot) : Grid m L :=
  ((u.1,u.2.1),slot m L t u.2.2)
def sample (m L : ℕ) (t : ℝ) (p : Pad) : Grid m L := tag m L t (p.X,p.Y,p.T)

theorem mult_flat (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (u : p.Fits m) (v : stable m L t q c p) (z : boxRoots m L i c)
    {x : Site} {r : ℝ} (hx : x ∈ p.box.sites) (hr : p.box.t0 ≤ r ∧ r < p.box.t1) :
    mult q z.1 (coord m x,slot m L t r) = mult q z.1 (sample m L t p) := by
  obtain ⟨ax,ay,az⟩ := shades z
  obtain ⟨j,k⟩ := mem_s.1 hx
  dsimp only [Pad.box] at j k
  have a1 := hits_flat a (dimX q) ax v.1 u.1 (s:=(x.1:ℝ))
    ⟨by exact_mod_cast j.1,by exact_mod_cast j.2⟩
  have a2 := hits_flat a (dimY q) ay v.2.1 u.2.1 (s:=(x.2:ℝ))
    ⟨by exact_mod_cast k.1,by exact_mod_cast k.2⟩
  have a3 := hits_flat b (dimT q) az v.2.2 u.2.2 hr
  simp only [indexA,sub_zero,div_one,Int.floor_intCast,Int.floor_natCast,Int.cast_natCast] at a1 a2
  unfold mult
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) a1 a2) a3

end Oct
end FH.DT
#print axioms FH.DT.Oct.coeff_sq
#print axioms FH.DT.Oct.mult_flat

