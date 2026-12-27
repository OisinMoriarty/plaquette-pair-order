/-
For each event the largest logarithmic gap cost is bounded by the costs of the two neighbouring cyclic gaps. This charges the last-to-first gap twice, including for short lists.
-/
import FH.DT_Sweep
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
def pen (q d : ℝ) := logp (q / d)
def circ (m : ℕ) (x y : ℝ) := |liftR m (x - m / 2) y - x|
def wt (q : ℝ) (m : ℕ) (l : List TE) (x : ℝ) : ℝ :=
  ((l.filter fun e => decide (e.1 ≠ x)).map fun e => pen q (circ m x e.1)).foldr max 0

theorem pen_nn (q d : ℝ) : 0 ≤ pen q d := le_max_left _ _
theorem pen_anti {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (h : a ≤ b) : pen q b ≤ pen q a :=
  max_le_max le_rfl (Real.log_le_log (div_pos hq (ha.trans_le h)) (div_le_div_of_nonneg_left hq.le ha h))
theorem pen_zero (q : ℝ) : pen q 0 = 0 := by simp [pen,logp]

theorem peak_nn (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons _ _ ih => exact le_max_of_le_right ih
theorem peak_le {l : List ℝ} {r : ℝ} (h : 0 ≤ r) (k : ∀ t ∈ l, t ≤ r) : l.foldr max 0 ≤ r := by
  induction l with
  | nil => exact h
  | cons x xs ih => exact max_le (k x List.mem_cons_self) (ih fun y hy => k y (List.mem_cons_of_mem _ hy))
theorem le_peak {l : List ℝ} {t : ℝ} (h : t ∈ l) : t ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.1 h with e|e
    · exact le_max_of_le_left e.le
    · exact le_max_of_le_right (ih e)

variable {q a b x y z : ℝ} {m : ℕ} {l : List TE}

/-- Every representative of a point on the circle lies outside the open interval between the neighbours. -/
theorem circ_out (hm : 0 < m) (h : y ≤ a ∨ b ≤ y) (w1 : y-m ≤ a) (w2 : b ≤ y+m) :
    x-a ≤ circ m x y ∨ b-x ≤ circ m x y := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  let k := ⌊(y - (x - m / 2))/m⌋
  change x-a ≤ |y-m*(k:ℝ)-x| ∨ b-x ≤ |y-m*(k:ℝ)-x|
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have r : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    right
    exact (show b-x ≤ y-m*(k:ℝ)-x by linarith [mul_le_mul_of_nonneg_left r d0.le]).trans (le_abs_self _)
  · rw [hz]; push_cast
    rcases h with h|h
    · exact Or.inl ((show x-a ≤ -(y-m*0-x) by linarith).trans (neg_le_abs _))
    · exact Or.inr ((show b-x ≤ y-m*0-x by linarith).trans (le_abs_self _))
  · have r : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    left
    exact (show x-a ≤ -(y-m*(k:ℝ)-x) by linarith [mul_le_mul_of_nonneg_left r d0.le]).trans (neg_le_abs _)

theorem wt_le (hm : 0 < m) (hq : 0 < q) (ha : a < x) (hb : x < b)
    (sep : ∀ e ∈ l, e.1 ≠ x → e.1 ≤ a ∨ b ≤ e.1)
    (w1 : ∀ e ∈ l, e.1-m ≤ a) (w2 : ∀ e ∈ l, b ≤ e.1+m) :
    wt q m l x ≤ pen q (x-a) + pen q (b-x) := by
  refine peak_le (add_nonneg (pen_nn ..) (pen_nn ..)) ?_
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 ht
  obtain ⟨e1,e2⟩ := List.mem_filter.1 he
  rcases circ_out (x := x) hm (sep e e1 (of_decide_eq_true e2)) (w1 _ e1) (w2 _ e1) with u|u
  · exact (pen_anti hq (sub_pos.mpr ha) u).trans (le_add_of_nonneg_right (pen_nn ..))
  · exact (pen_anti hq (sub_pos.mpr hb) u).trans (le_add_of_nonneg_left (pen_nn ..))

def adj (q : ℝ) (v : List ℝ) : ℝ := (((v.zip v.tail).map fun p => p.2 - p.1).map (pen q)).sum
theorem chain_wt (hm : 0 < m) (hq : 0 < q) (v : List ℝ)
    (srt : (x::v).Pairwise (· < ·)) (ha : a < x) (hb : ∀ t ∈ x::v, t < b)
    (cov : ∀ e ∈ l, e.1 ≤ a ∨ e.1 ∈ x::v ∨ b ≤ e.1)
    (w1 : ∀ e ∈ l, e.1-m ≤ a) (w2 : ∀ e ∈ l, b ≤ e.1+m)
    (last : (x::v).getLast? = some z) :
    ((x::v).map (wt q m l)).sum ≤ pen q (x-a) + 2 * adj q (x::v) + pen q (b-z) := by
  induction v generalizing x a with
  | nil =>
    simp only [List.getLast?_singleton,Option.some.injEq] at last
    have t := wt_le hm hq ha (hb x List.mem_cons_self) (l := l) (fun e he ne => by
      rcases cov e he with hh|hh|hh
      · exact Or.inl hh
      · exact False.elim (ne (by simpa using hh))
      · exact Or.inr hh) w1 w2
    subst z; simpa [adj] using t
  | cons y v ih =>
    obtain ⟨xlt,yr⟩ := List.pairwise_cons.1 srt
    have xy := xlt y List.mem_cons_self
    have yb := hb y (by simp)
    have t := wt_le hm hq ha xy (l := l) (fun e he ne => by
      rcases cov e he with h|h|h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with h'|h'
        · exact False.elim (ne h')
        · rcases List.mem_cons.1 h' with e'|e'
          · exact Or.inr e'.symm.le
          · exact Or.inr ((List.pairwise_cons.1 yr).1 _ e').le
      · exact Or.inr (yb.le.trans h)) w1 (fun e he => yb.le.trans (w2 e he))
    have u := ih yr xy (fun t ht => hb t (List.mem_cons_of_mem _ ht))
      (fun e he => by
        rcases cov e he with h|h|h
        · exact Or.inl (h.trans ha.le)
        · rcases List.mem_cons.1 h with h'|h'
          · exact Or.inl h'.le
          · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h)) (fun e he => (w1 e he).trans ha.le) last
    rw [List.map_cons,List.sum_cons,show adj q (x::y::v) = pen q (y-x)+adj q (y::v) by simp [adj]]
    linarith


theorem le_last {v : List ℝ} (srt : (x::v).Pairwise (· < ·)) (last : (x::v).getLast? = some z) :
    z ∈ x::v ∧ ∀ y ∈ x::v, y ≤ z := by
  induction v generalizing x with
  | nil => simp at last; simp [last]
  | cons y v ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.1 srt
    obtain ⟨h,t⟩ := ih g last
    refine ⟨List.mem_cons_of_mem _ h,fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl|k
    · exact (f _ h).le
    · exact t _ k

theorem cycle_wt (hm : 0 < m) (hq : 0 < q) {v : List ℝ}
    (srt : v.Pairwise (· < ·)) (rng : ∀ t ∈ v, 0 < t ∧ t < m)
    (cov : ∀ e ∈ l, e.1 ∈ v) :
    (v.map (wt q m l)).sum ≤ 2 * ((cycGaps m v).map (pen q)).sum := by
  unfold cycGaps gaps
  dsimp only
  rw [List.mergeSort_of_sorted (srt.imp (fun h => by simpa using h.le))]
  cases v with
  | nil => simp
  | cons x v =>
    let z := (x::v).getLast (by simp)
    have last : (x::v).getLast? = some z := List.getLast?_eq_getLast _
    obtain ⟨zmem,yz⟩ := le_last srt last
    have x0 := (rng x List.mem_cons_self).1
    have zm := (rng z zmem).2
    have xy : ∀ y ∈ x::v, x ≤ y := fun y hy => by
      rcases List.mem_cons.1 hy with rfl|h
      · exact le_rfl
      · exact ((List.pairwise_cons.1 srt).1 y h).le
    have h : z-(m:ℝ) < x := by linarith
    have u := chain_wt (l := l) (b := x+m) hm hq v srt h
      (fun y hy => by linarith [yz y hy])
      (fun e he => Or.inr (Or.inl (cov e he)))
      (fun e he => sub_le_sub_right (yz _ (cov e he)) _)
      (fun e he => add_le_add_right (xy _ (cov e he)) _) last
    rw [last,List.head?_cons]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    rw [show x-(z-m) = x+m-z by ring] at u
    unfold adj at u
    simp only [List.map_cons,List.sum_cons] at u
    linarith

theorem all_wt (hm : 0 < m) (hq : 0 < q) {h : THist} (r : RegT m (0,0) h) :
    (h.2.map fun e => wt q m h.2 e.1).sum ≤ 2 * ((cycGaps m (h.2.map (·.1))).map (pen q)).sum := by
  have srt : (h.2.map (·.1)).Pairwise (· < ·) := List.pairwise_map.2 r.srt
  have t := cycle_wt (l := h.2) hm hq srt
    (fun t ht => by obtain ⟨e,he,rfl⟩ := List.mem_map.1 ht; exact r.rng e he)
    (fun e he => List.mem_map_of_mem he)
  rw [List.map_map] at t
  exact t

theorem gap_sw {P : Params} {y : Site × ℝ} {h : THist} :
    GapSum P a m y h ↔ sw m y.1 h.2 (fun e => wt (qpr P m) m h.2 e.1) ≤
      (m:ℝ)^P.σ*(a^2*(m:ℝ)^3)/m := by
  have c : ∀ e : TE, (! (cutActs m y e).isEmpty) = decide (Crs m y.1 e.2) := by
    rintro ⟨t,e⟩
    simp [← crs_iff (y := y) (t := t)]
    cases cutActs m y (t,e) <;> simp
  unfold GapSum sw
  simp only [c]
  rfl

theorem gap_est {P : Params} {Φ : ℕ → History → ℝ} {w : V3_D} {A' C η : ℝ} {o : Site}
    {hm : 0 < m} (hd : b₀ ∣ m) (ms : MeasT Φ m) (ha : 0 < a)
    (mo : Moments P Φ m hm w o A' C)
    (h : (b₀:ℝ)/m / ((m:ℝ)^P.σ*(a^2*(m:ℝ)^3)/m) * 2 * (C * (m:ℝ)^(2*P.δ) * A') ≤ η) :
    mix P Φ m w o (miss (GapSum P a m)) ≤ er η * Zper P Φ m w := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  let V := (m:ℝ)^P.σ*(a^2*(m:ℝ)^3)/m
  have v0 : 0 < V := by unfold V; positivity
  refine le_trans ?_ (er_smul (by positivity) mo.gap h)
  refine mix_bound hd hm ms jm_gap fun t reg => ?_
  have c := sw_markov (E := GapSum P a m) (h := t) (v := fun e => wt (qpr P m) m t.2 e.1)
    hd hm o zero_le_one v0 (fun _ => peak_nn _) (fun y hy => by
      rw [one_mul]; exact (not_le.1 (fun k => hy (gap_sw.2 k))).le)
  rw [mul_one] at c
  refine c.trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (b₀:ℝ)/m/V),mul_assoc]
  refine mul_le_mul_left' ?_ _
  unfold gapX
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.ofReal_le_ofReal (all_wt hm (Real.exp_pos _) reg)
end FH.DT
#print axioms FH.DT.gap_est

