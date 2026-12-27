/-
The normal sweep for one spatial direction on any translate of the b₀ grid, and weighted-event averages.
-/
import FH.DT_Seam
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

open Classical
abbrev TE := ℝ × FreeEvent
def shifted (o : Site) (i j : ℕ) : Site := (((b₀ * i : ℕ), (b₀ * j : ℕ)) : Site) + o
def sw (m : ℕ) (p : Site) (l : List TE) (v : TE → ℝ) : ℝ :=
  ((l.filter fun e => decide (Crs m p e.2)).map v).sum

variable {m : ℕ} {l : List TE} {v : TE → ℝ} {p o : Site}

theorem wrap (hm : 0 < m) {o z : ℤ} (h : liftZ m o (z + 1) ≠ liftZ m o z + 1) :
    liftZ m o z = o + m - 1 ∧ liftZ m o (z + 1) = o := by
  have a1 := lfZ hm o z
  have a2 := lfZ hm o (z+1)
  have e : liftZ m o z = o + m - 1 := by
    by_contra ne
    refine h (uniqZ hm ⟨a2.1,a2.2.1⟩ ⟨by omega,by omega⟩ ?_)
    rw [a2.2.2,Int.add_emod,← a1.2.2,← Int.add_emod]
  refine ⟨e,uniqZ hm ⟨a2.1,a2.2.1⟩ ⟨le_rfl,by omega⟩ ?_⟩
  rw [a2.2.2, Int.add_emod, ← a1.2.2, ← Int.add_emod, e,
    show o + (m : ℤ) - 1 + 1 = o + m by ring, Int.add_emod_right]

theorem cross_coord (hm : 0 < m) (e : FreeEvent) :
    ∃ (hor : Bool) (z : ℤ), ∀ p, Crs m p e → (if hor then p.1 else p.2) % m = z % m := by
  cases e with
  | pin => exact ⟨true,0,fun _ h => False.elim h⟩
  | move x hor a b a' b' =>
    cases hor
    · refine ⟨false,x.2+1,fun p h => ?_⟩
      have ne : liftZ m p.2 (x.2+1) ≠ liftZ m p.2 x.2 + 1 := fun f => h (Prod.ext rfl f)
      simpa only [(wrap hm ne).2] using (lfZ hm p.2 (x.2+1)).2.2
    · refine ⟨true,x.1+1,fun p h => ?_⟩
      have ne : liftZ m p.1 (x.1+1) ≠ liftZ m p.1 x.1 + 1 := fun f => h (Prod.ext f rfl)
      simpa only [(wrap hm ne).2] using (lfZ hm p.1 (x.1+1)).2.2

theorem unique_row (hd : b₀ ∣ m) (hm : 0 < m) (o z : ℤ) :
    ∃ k : ℕ, ∀ i ∈ Finset.range (m/b₀), ((b₀*i : ℕ) + o : ℤ) % m = z % m → i = k := by
  by_cases ha : ∃ i ∈ Finset.range (m/b₀), ((b₀*i : ℕ) + o : ℤ) % m = z % m
  · obtain ⟨k,hk,he⟩ := ha
    refine ⟨k,fun i hi h => ?_⟩
    have rng : ∀ i ∈ Finset.range (m/b₀), o ≤ ((b₀*i : ℕ) + o : ℤ) ∧ ((b₀*i : ℕ) + o : ℤ) < o + m := by
      intro t ht
      have q := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 ht) (show 0 < b₀ by norm_num [b₀])
      rw [Nat.mul_div_cancel' hd] at q
      omega
    have e := uniqZ hm (rng i hi) (rng k hk) (h.trans he.symm)
    unfold b₀ at e; omega
  · exact ⟨0,fun i hi h => False.elim (ha ⟨i,hi,h⟩)⟩


theorem sw_one (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) (e : FreeEvent) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range (m/b₀), ∑ j ∈ Finset.range (m/b₀), if Crs m (shifted o i j) e then x else 0) ≤
    (m/b₀ : ℕ)*x := by
  obtain ⟨hor,z,u⟩ := cross_coord hm e
  obtain ⟨k,f⟩ := unique_row hd hm (if hor then o.1 else o.2) z
  have si : ∀ g : ℕ → Prop, (∀ i ∈ Finset.range (m/b₀), g i → i=k) →
      (∑ i ∈ Finset.range (m/b₀), if g i then x else 0) ≤ x := by
    intro g h
    refine le_trans (Finset.sum_le_sum (g := fun i => if i=k then x else 0) ?_) ?_
    · intro i hi
      dsimp only
      split <;> rename_i h'
      · rw [if_pos (h i hi h')]
      · split <;> first | exact hx | exact le_rfl
    · rw [Finset.sum_ite_eq']; split <;> first | exact le_rfl | exact hx
  cases hor
  · refine le_trans (Finset.sum_le_sum (g := fun _ => x) fun i _ => si _
      (fun j hj h => f j hj (u _ h))) ?_
    simp
  · rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (g := fun _ => x) fun j _ => si _
      (fun i hi h => f i hi (u _ h))) ?_
    simp

theorem sw_nn (v0 : ∀ e, 0 ≤ v e) : 0 ≤ sw m p l v :=
  List.sum_nonneg fun _ h => by obtain ⟨e,_,rfl⟩ := List.mem_map.1 h; exact v0 e

theorem sw_sum (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) (l : List TE) (v0 : ∀ e, 0 ≤ v e) :
    (∑ i ∈ Finset.range (m/b₀), ∑ j ∈ Finset.range (m/b₀), sw m (shifted o i j) l v) ≤
    (m/b₀ : ℕ)*(l.map v).sum := by
  induction l with
  | nil => simp [sw]
  | cons e l ih =>
    have e1 : ∀ p, sw m p (e::l) v = (if Crs m p e.2 then v e else 0) + sw m p l v := by
      intro p
      by_cases h : Crs m p e.2 <;> simp [sw,h]
    simp only [e1,Finset.sum_add_distrib,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (sw_one hd hm o _ (v0 e)) ih


theorem sw_markov (hd : b₀ ∣ m) (hm : 0 < m) (o : Site) {E : Site × ℝ → THist → Prop}
    {h : THist} {K V : ℝ} (k0 : 0 ≤ K) (v' : 0 < V) (v0 : ∀ e, 0 ≤ v e)
    (test : ∀ y, ¬ E y h → V ≤ K * sw m y.1 h.2 v) :
    place m o (miss E) h ≤ er ((b₀ : ℝ)/m * K/V) * er ((h.2.map v).sum) := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : 0 < m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have s0 : 0 ≤ (h.2.map v).sum :=
    List.sum_nonneg fun _ h => by obtain ⟨e,_,rfl⟩ := List.mem_map.1 h; exact v0 e
  have f0 : 0 ≤ (b₀:ℝ)/m*K/V := by positivity
  have u : ∀ y, miss E y h ≤ er (K/V * sw m y.1 h.2 v) := by
    intro y
    unfold miss FH.ind
    split
    next e =>
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [div_mul_eq_mul_div,le_div_iff₀ v',one_mul]; exact test y e)
    · exact zero_le _
  unfold place meanPl
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (pl_pos hd hm)).ne' ENNReal.ofReal_ne_top]
  let F := fun i j => K/V * sw m (shifted o i j) h.2 v * m
  have fn : ∀ i j, 0 ≤ F i j :=
    fun i j => mul_nonneg (mul_nonneg (by positivity) (sw_nn v0)) d0.le
  refine le_trans (b := ∑ i ∈ Finset.range (m/b₀), ∑ j ∈ Finset.range (m/b₀), er (F i j)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine le_trans (lintegral_mono (g := fun _ => er (K/V * sw m (shifted o i j) h.2 v))
      (fun t => u _)) ?_
    rw [setLIntegral_const,Real.volume_Ico,sub_zero,← ENNReal.ofReal_mul
      (mul_nonneg (by positivity) (sw_nn v0))]
  · simp_rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range (m/b₀)) (fun j _ => fn _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => fn i j),
      ← ENNReal.ofReal_mul f0,← ENNReal.ofReal_mul (mul_nonneg f0 s0)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold F
    simp only [← Finset.sum_mul,← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sw_sum hd hm o h.2 v0)
      (by positivity)) d0.le) (le_of_eq ?_)
    have bn : (b₀:ℝ)*(m/b₀ : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hd
    field_simp
    rw [← bn]
    ring

theorem count_sw (m : ℕ) (y : Site × ℝ) (h : THist) :
    ((cutRec m y h).acts.length : ℝ) = 2 * sw m y.1 h.2 (fun _ => 1) := by
  change ((h.2.map (cutActs m y)).flatten.length : ℝ) = _
  generalize h.2 = l
  induction l with
  | nil => simp [sw]
  | cons e l ih =>
    have c : (cutActs m y e).length = if Crs m y.1 e.2 then 2 else 0 := by
      rcases e with ⟨t,e⟩; cases e with
      | pin => simp [cutActs,Crs]
      | move =>
        unfold cutActs Crs lf
        dsimp only
        split_ifs <;> simp_all only [List.length_cons,List.length_nil,ne_eq,not_true_eq_false,
          not_false_eq_true]
    rw [List.map_cons,List.flatten_cons,List.length_append,c,Nat.cast_add,ih]
    by_cases h : Crs m y.1 e.2 <;> simp [sw,h]
    ring

theorem count_est {P : Params} {Φ : ℕ → History → ℝ} {w : V3_D} {A' C η : ℝ}
    {hm : 0 < m} (hd : b₀ ∣ m) (ms : MeasT Φ m)
    (mo : Moments P Φ m hm w o A' C)
    (h : (b₀:ℝ)/m * 2/(m : ℝ)^(2+3*P.σ)*(C*(m : ℝ)^3) ≤ η) :
    mix P Φ m w o (miss (CountOK P m)) ≤ er η * Zper P Φ m w := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ (er_smul (by positivity) mo.len h)
  refine mix_bound hd hm ms jm_count fun a _ => ?_
  have c := sw_markov (E := CountOK P m) (h := a) hd hm o (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 < (m : ℝ)^(2+3*P.σ) by positivity) (fun _ => zero_le_one) (fun y hy => by
      rw [← count_sw]; exact (not_le.1 hy).le)
  simpa [numX] using c

end FH.DT
#print axioms FH.DT.sw_markov
#print axioms FH.DT.count_est

