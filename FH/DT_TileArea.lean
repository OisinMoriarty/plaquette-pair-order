/-
Total site area and total crossing incidence on a whole level. Bounds are uniform in the dyadic depth.
-/
import FH.DT_ZeroTiles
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
namespace Squares
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j : ℕ} {r t x : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}
  {A' C C' : ℝ}

def area (Q : Box) (T : Tile) : ℝ := if T.f.temporal then (T.sites Q).card else 0

theorem area_sum (hl : Q.OnLattice) (j : ℕ) :
    ∑ T ∈ tilesAt j, area Q T ≤ 6*(Q.sites.card:ℝ) := by
  rw [FH.Fin.sum_tilesAt]
  refine le_trans (b:=∑ _ : Face, (Q.sites.card:ℝ)) (Finset.sum_le_sum fun f _ => ?_) ?_
  · by_cases h : f.temporal = true
    · have s := FH.Fin.siteSum_level hl (fun _ => (1:ℝ)) f h j
      simpa [area,h,FH.Fin.siteSum] using s.le
    · simp [area,h]
  · simp [show Fintype.card Face = 6 by decide]

theorem kp_sum (hd : b₀ ∣ m) (hm : 0 < m) (y : Site × ℝ) (h : THist) (j : ℕ) :
    ∑ T ∈ tilesAt j, (KP (cutBox m hm y) (cutRec m y h) T:ℝ) ≤
      6*sw m y.1 h.2 (fun _ => 1) := by
  have mul : ∀ (l : List TE) (v : TE → ℝ), 6 * wsum l v = wsum l (fun e => 6*v e) := by
    intro l v
    induction l with
    | nil => simp [wsum]
    | cons e l ih => unfold wsum at *; simp [mul_add,ih]
  refine (Finset.sum_le_sum (fun T _ => kp_le (hm:=hm) (y:=y) (U:=T) h)).trans ?_
  rw [wsum_idx,sw_eq,mul]
  refine wsum_mono fun e he => ?_
  by_cases c : Crs m y.1 e.2
  · simpa [c] using all_faces hd hm j y e
  · have n : ∀ W, ¬ Hits m hm y W e := fun _ hw => c (hits_crs hw)
    simp [tick,n,c]

theorem count_le (a : |P.ν-1| ≤ 1/400) (R : Finset Site) (w : Word) :
    |(count R w:ℝ) - P.ν*R.card| ≤ 4*R.card := by
  have v (x : Site) : |((w x).n:ℝ) - P.ν| ≤ 4 := by
    obtain ⟨a,b⟩ := abs_le.1 a
    cases (w x) <;> norm_num [Letter.n] <;> rw [abs_le] <;> constructor <;> linarith
  have h := (Finset.abs_sum_le_sum_abs (fun x => ((w x).n:ℝ)-P.ν) R).trans
    (Finset.sum_le_sum (fun x _ => v x))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Int.cast_sum,
    mul_comm (R.card:ℝ)] at h
  exact h

theorem flux_abs (a : |P.ν-1| ≤ 1/400) (Q : Box) (lam : Record) (T : Tile) :
    |flux P Q lam T| ≤ 4*area Q T + 2*KP Q lam T := by
  have s : |(sumDn (onTile Q lam T):ℝ)| ≤ 2*KP Q lam T := by
    simpa [Rows.seg] using Rows.seg_le Q lam (fun _ => true) T
  unfold flux area NP
  cases e : T.f <;> simp only [Face.temporal,Bool.false_eq_true,if_false,if_true,
    mul_zero,zero_add,abs_neg]
  all_goals first
    | exact s
    | exact (abs_sub _ _).trans (add_le_add (count_le a _ _) s)
    | exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact count_le a _ _) s)

theorem whole_trace (hd : b₀ ∣ m) (hm : 0 < m) (a : |P.ν-1| ≤ 1/400)
    (hr : 0 < r) (y : Site × ℝ) (h : THist) (j : ℕ) :
    trL P r j (cutBox m hm y) (cutRec m y h) ≤
      r*(24*(m:ℝ)^2+12*sw m y.1 h.2 (fun _ => 1)) := by
  let Q := cutBox m hm y
  let lam := cutRec m y h
  have hl : Q.OnLattice := ⟨by simp [Q,cutBox],by simp [Q,cutBox],hd,hd⟩
  have g := area_sum hl j
  have e : (Q.sites.card:ℝ) = (m:ℝ)^2 := by simp [Q,cutBox,Box.sites,sq]
  rw [e] at g
  have u (x : ℝ) : r^3*hfun (x/r^2) ≤ r*|x| := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hr.le 3)).trans_eq ?_
    rw [abs_div,abs_of_nonneg (sq_nonneg r)]
    field_simp
  refine le_trans (b:=∑ T ∈ tilesAt j, r*(4*area Q T + 2*KP Q lam T)) (Finset.sum_le_sum (fun T _ =>
    (u _).trans (mul_le_mul_of_nonneg_left (flux_abs a _ _ T) hr.le))) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  dsimp only [lam,Q] at *
  linarith [kp_sum hd hm y h j]

end Squares
end FH.DT
#print axioms FH.DT.Squares.whole_trace

