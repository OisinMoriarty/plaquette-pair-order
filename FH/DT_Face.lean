/-
Each ordinary gap of each cut face is bounded by the cyclic charge of its earlier cut event.
-/
import FH.DT_Gap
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
variable {m : ℕ} {t x y q : ℝ} {l : List TE}

theorem circ_pos (hm : 0 < m) (hx : 0 < x ∧ x < m) (hy : 0 < y ∧ y < m) (hne : y ≠ x) :
    0 < circ m x y := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine abs_pos.2 ?_
  unfold liftR
  intro e
  let k := ⌊(y - (x - m/2))/m⌋
  change y - m * (k:ℝ) - x = 0 at e
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have r : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left r d0.le]
  · rw [hz,Int.cast_zero] at e; exact hne (by linarith)
  · have r : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_left r d0.le]

theorem circ_le (hm : 0 < m) (x y t : ℝ) :
    circ m x y ≤ |liftR m t y - liftR m t x| := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  set z := liftR m (x - m/2) y - x
  have b : -(m:ℝ)/2 ≤ z ∧ z ≤ (m:ℝ)/2 := by
    obtain ⟨l,u⟩ := liftR_mem hm (x - m/2) y
    unfold z; constructor <;> linarith
  let k := ⌊(y-t)/m⌋ - ⌊(x-t)/m⌋ - ⌊(y - (x - m/2))/m⌋
  have e : liftR m t y - liftR m t x = z - m*(k:ℝ) := by
    unfold k z liftR; push_cast; ring
  rw [e]
  change |z| ≤ _
  rcases lt_trichotomy k 0 with hn|hz|hp
  · have r : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    refine le_trans (abs_le.2 ⟨?_,?_⟩) (le_abs_self _)
    all_goals linarith [mul_le_mul_of_nonneg_left r d0.le]
  · rw [hz]; simp
  · have r : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    refine le_trans (abs_le.2 ⟨?_,?_⟩) (neg_le_abs _)
    all_goals linarith [mul_le_mul_of_nonneg_left r d0.le]

def lwt (q : ℝ) (m : ℕ) (t : ℝ) (l : List TE) (s : ℝ) : ℝ :=
  (l.map fun e => pen q |liftR m t e.1 - s|).foldr max 0

theorem lwt_le (hm : 0 < m) (hq : 0 < q) (rng : ∀ e ∈ l, 0 < e.1 ∧ e.1 < m)
    (hx : 0 < x ∧ x < m) : lwt q m t l (liftR m t x) ≤ wt q m l x := by
  refine peak_le (peak_nn _) ?_
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.1 hv
  by_cases eq : e.1 = x
  · rw [eq,sub_self,abs_zero,pen_zero]; exact peak_nn _
  refine (pen_anti hq (circ_pos hm hx (rng e he) eq) (circ_le hm _ _ _)).trans (le_peak ?_)
  exact List.mem_map.2 ⟨e,List.mem_filter.2 ⟨he,decide_eq_true eq⟩,rfl⟩

theorem adj_lwt : ∀ (v : List ℝ), v.Pairwise (· ≤ ·) →
    (∀ y ∈ v, ∃ e ∈ l, liftR m t e.1 = y) → adj q v ≤ (v.map (lwt q m t l)).sum
  | [], _, _ => by simp [adj]
  | [x], _, _ => by simp [adj]; exact peak_nn _
  | x :: y :: v, hs, hv => by
    obtain ⟨f,g⟩ := List.pairwise_cons.1 hs
    obtain ⟨e,he,hy⟩ := hv y (by simp)
    have p : pen q (y-x) ≤ lwt q m t l x := by
      exact le_peak (List.mem_map.2 ⟨e,he,by rw [hy,abs_of_nonneg (sub_nonneg.2 (f y List.mem_cons_self))]⟩)
    rw [show adj q (x::y::v) = pen q (y-x)+adj q (y::v) by simp [adj],List.map_cons,List.sum_cons]
    exact add_le_add p (adj_lwt _ g (fun r hr => hv r (List.mem_cons_of_mem _ hr)))

theorem gaps_lwt (v : List ℝ) (hv : ∀ y ∈ v, ∃ e ∈ l, liftR m t e.1 = y) :
    ((gaps v).map (pen q)).sum ≤ (v.map (lwt q m t l)).sum := by
  let z := v.mergeSort fun a b => decide (a ≤ b)
  have perm : z.Perm v := List.mergeSort_perm _ _
  have sorted : z.Pairwise (· ≤ ·) := List.sorted_mergeSort' _ _
  exact (adj_lwt z sorted (fun y hy => hv y (perm.mem_iff.1 hy))).trans_eq (perm.map _).sum_eq


theorem face_time (m : ℕ) (u : Site × ℝ) (f : Face) (e : TE) :
    (((cutActs m u e).filter fun b => b.f = f).map (·.t)) = [] ∨
      ((((cutActs m u e).filter fun b => b.f = f).map (·.t)) = [liftR m u.2 e.1] ∧ Crs m u.1 e.2) := by
  by_cases h : Crs m u.1 e.2
  · rcases e with ⟨t,e⟩
    cases e with
    | pin => simp [cutActs]
    | move x hor a b a' b' =>
      change lf m u.1 (nbr x hor) ≠ nbr (lf m u.1 x) hor at h
      have c := h
      unfold lf at c
      simp only [cutActs,c,if_false,Crs]
      cases hor <;> cases f <;> simp <;> exact h
  · have q : cutActs m u e = [] := not_ne_iff.1 (fun hh => h (crs_iff.1 hh))
    simp [q]

def fts (m : ℕ) (u : Site × ℝ) (f : Face) (l : List TE) : List ℝ :=
  (((l.map (cutActs m u)).flatten.filter fun b => b.f = f).map (·.t))

theorem fts_charge (hm : 0 < m) (hq : 0 < q) (u : Site × ℝ) (f : Face)
    (rng : ∀ e ∈ l, 0 < e.1 ∧ e.1 < m) (d : List TE) (sub : d ⊆ l) :
    (∀ y ∈ fts m u f d, ∃ e ∈ l, liftR m u.2 e.1 = y) ∧
    ((fts m u f d).map (lwt q m u.2 l)).sum ≤ sw m u.1 d (fun e => wt q m l e.1) := by
  induction d with
  | nil => simp [fts,sw]
  | cons e d ih =>
    have he := sub List.mem_cons_self
    obtain ⟨r,s⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have e1 : fts m u f (e::d) =
        (((cutActs m u e).filter fun b => b.f=f).map (·.t)) ++ fts m u f d := by
      simp [fts]
    have e2 : sw m u.1 (e::d) (fun a => wt q m l a.1) =
        (if Crs m u.1 e.2 then wt q m l e.1 else 0) + sw m u.1 d (fun a => wt q m l a.1) := by
      by_cases h : Crs m u.1 e.2 <;> simp [sw,h]
    rw [e1,e2]
    rcases face_time m u f e with h|⟨h,h'⟩
    · rw [h,List.nil_append]
      refine ⟨r,s.trans (le_add_of_nonneg_left ?_)⟩
      split <;> first | exact le_rfl | exact peak_nn _
    · rw [h,List.singleton_append,List.map_cons,List.sum_cons,if_pos h']
      refine ⟨?_,add_le_add (lwt_le hm hq rng (rng _ he)) s⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl|hy
      · exact ⟨e,he,rfl⟩
      · exact r y hy

theorem face_gap {P : Params} {a : ℝ} (hm : 0 < m) (u : Site × ℝ) (h : THist)
    (reg : RegT m (0,0) h) (gap : GapSum P a m u h) : FaceGap P m a u h := by
  intro f
  obtain ⟨r,s⟩ := fts_charge hm (show 0 < qpr P m from Real.exp_pos _) u f reg.rng h.2 (fun _ g => g)
  exact (gaps_lwt _ r).trans (s.trans (gap_sw.1 gap))

end FH.DT
#print axioms FH.DT.face_gap

