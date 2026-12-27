/-
Sum over all tiles at one level and every spatial lattice translate and discrete time offset, for a fixed phase.
-/
import FH.DT_Normals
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

theorem one_panel (hd : b₀ ∣ m) (lv : Level m L j N) {T : Tile} (hT : T ∈ tilesAt j)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) (hm : 0 < m) (z : Site) :
    ∑ q ∈ offsets m L, (rj m j)^3*hfun (signal P m L hm z t h T q/(rj m j)^2) ≤
      (rj m j)^2*(312*total U (N+1)) := by
  obtain ⟨f,j',a,b⟩ := T
  obtain ⟨eq,ha,hb⟩ := mem_tilesAt_D.1 hT
  change j' = j at eq
  subst j'
  obtain ⟨F,o,l,g,e⟩ := panel hd lv ha hb reg p ht pk hm z f
  have u (x y : ℝ) (h : |x| = |y|) (r : ℝ) : hfun (x/r) = hfun (y/r) := by
    unfold hfun
    rw [← sq_abs (x/r),← sq_abs (y/r),abs_div,abs_div,h]
  rw [← Finset.mul_sum]
  have w := lv.width
  have d : 0 < rj m j := by linarith
  have v : ∑ q ∈ offsets m L, hfun (signal P m L hm z t h ⟨f,j,a,b⟩ q/(rj m j)^2) ≤
      gauge F ((rj m j)^2) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun q hq => u _ _ (e q hq) _))) ?_
    exact embed_le o l (f:=fun x => hfun (F x/(rj m j)^2))
      (fun _ => le_min (sq_nonneg _) (abs_nonneg _))
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left v d.le).trans g) (sq_nonneg _)

theorem sum_level (hd : b₀ ∣ m) (lv : Level m L j N)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) (hm : 0 < m) (z : Site) :
    ∑ q ∈ offsets m L, trL P (rj m j) j (cutBox m hm (sampling m L z t q))
      (cutRec m (sampling m L z t q) h) ≤ 1872*(m:ℝ)^2*total U (N+1) := by
  unfold trL
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun T hT => one_panel hd lv hT reg p ht pk hm z)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have h0 : 0 ≤ total U (N+1) := Finset.sum_nonneg fun i hi => mul_nonneg
    (by positivity) (pk i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).1
  refine (mul_le_mul_of_nonneg_right (card_tilesAt j) (by positivity)).trans_eq ?_
  unfold rj
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  field_simp
  ring

theorem sample_tr (hd : b₀ ∣ m) (lv : Level m L j N)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) (hm : 0 < m) (z : Site) :
    ∑ q ∈ offsets m L, cutX m hm (trL P (rj m j) j) (sampling m L z t q) h ≤
      er (1872*(m:ℝ)^2*total U (N+1)) := by
  have w := lv.width
  have d : 0 ≤ rj m j := by linarith
  unfold cutX
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => trL_nn d)]
  exact ENNReal.ofReal_le_ofReal (sum_level hd lv reg p ht pk hm z)

end Net
end FH.DT
#print axioms FH.DT.Net.sample_tr

