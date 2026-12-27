/-
The dyadic mesh and the injection of any fixed translated placement lattice into its full set of shifts.
-/
import FH.DT_SidePanel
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

def binsT (m : ℕ) := 2 ^ Nat.log 2 m
instance instBinsT (m : ℕ) : NeZero (binsT m) := ⟨by unfold binsT; positivity⟩

structure Level (m L j N : ℕ) : Prop where
  steps : 2^j*2^N = L
  small : (2:ℝ)^N ≤ rj m j
  big : rj m j ≤ 2*(2:ℝ)^N
  width : 1024 ≤ rj m j
  unit : dt m L ≤ 2

theorem level (a : Rows.Shape P m) (hj : j ≤ lastLevel P.B m) :
    Level m (binsT m) j (Nat.log 2 m - j) := by
  have b : 0 < P.B := by exact_mod_cast (show (0:ℝ)<P.B by linarith [a.B])
  have w : 1024 ≤ rj m j := by
    have z := (FH.Fin.lastLevel_spec _ _ b a.side).1
    exact le_trans a.B (z.trans (div_le_div_of_nonneg_left a.pos.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) hj)))
  have j' : j ≤ Nat.log 2 m := by
    refine hj.trans (Nat.log_mono_right ?_)
    exact Nat.floor_le_of_le (div_le_self a.pos.le (by linarith [a.B]))
  have b1 : (2:ℝ)^Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (NeZero.ne m)
  have b2 : (m:ℝ) < 2*(2:ℝ)^Nat.log 2 m := by
    rw [mul_comm,← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1<2) m
  refine ⟨by rw [← pow_add,Nat.add_sub_of_le j']; rfl,?_,?_,w,?_⟩
  · rw [rj,le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel j']
    exact b1
  · rw [rj,div_le_iff₀ (by positivity),mul_assoc,← pow_add,Nat.sub_add_cancel j']
    exact b2.le
  · unfold dt binsT
    push_cast
    exact (div_le_iff₀ (by positivity)).2 b2.le

abbrev Idx := ℕ × ℕ × ℕ
def offsets (m L : ℕ) := Finset.range (m/b₀) ×ˢ Finset.range (m/b₀) ×ˢ Finset.range L
def embed (m L : ℕ) (z : Site) (l : ℕ) (p : Idx) : Grid m L :=
  point m L (shifted z p.1 p.2.1) (p.2.2+l)

theorem embed_inj (m L : ℕ) [NeZero m] [NeZero L] (z : Site) (l : ℕ) :
    Set.InjOn (embed m L z l) (offsets m L) := by
  have dim {i j : ℕ} (hi : i < m/b₀) (hj : j < m/b₀)
      (e : (b₀:ZMod m)*i = (b₀:ZMod m)*j) : i = j := by
    have b : 0 < b₀ := by norm_num [b₀]
    have k := Nat.mul_div_le m b₀
    have ei := (Nat.mul_lt_mul_of_pos_left hi b).trans_le k
    have ej := (Nat.mul_lt_mul_of_pos_left hj b).trans_le k
    rw [← Nat.cast_mul,← Nat.cast_mul] at e
    have r := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt ei,ZMod.val_natCast_of_lt ej] at r
    exact Nat.eq_of_mul_eq_mul_left b r
  rintro ⟨i,j,k⟩ hp ⟨x,y,u⟩ hq h
  simp only [Finset.mem_coe,offsets,Finset.mem_product,Finset.mem_range] at hp hq
  simp [embed,point,shifted,coord] at h
  have g := congrArg ZMod.val h.2
  rw [ZMod.val_natCast_of_lt hp.2.2,ZMod.val_natCast_of_lt hq.2.2] at g
  exact Prod.ext (dim hp.1 hq.1 h.1.1) (Prod.ext (dim hp.2.1 hq.2.1 h.1.2) g)

theorem embed_le (z : Site) (l : ℕ) {f : Grid m L → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ p ∈ offsets m L, f (embed m L z l p) ≤ ∑ x, f x := by
  rw [← Finset.sum_image (embed_inj m L z l)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hf x

theorem shift_corner (m j a b : ℕ) (z : Site) (i k : ℕ) :
    corner m j a b (shifted z i k) = shifted (corner m j a b z) i k := by
  simp [corner,shifted,add_assoc]
theorem shift_begin (m j a : ℕ) (z : Site) (i k : ℕ) (p : Bool) :
    beginAt m j a (shifted z i k) p = shifted (beginAt m j a z p) i k := by
  cases p <;> simp [beginAt,shifted,add_assoc]
end Net
end FH.DT
#print axioms FH.DT.Net.level
#print axioms FH.DT.Net.embed_le

