/-
Read the bare term of H10 from the actual successful periodic word of
pmC. All actions are placed in cell-local coordinates. Jumps at the left
endpoint are present in both samples and do not enter the current.
-/
import FH.C86P_Support
import FH.C86P_Variation
import FH.C86P_Path

open MeasureTheory Filter Topology FH.PA FH.PB FH.R6 FH.C86B FH.HI
noncomputable section
namespace FH.C86P.Physical
open Classical

variable {d J : ℕ} [NeZero d] {ω : Hs d} {P : Params}

def record (ω : Hs d) (k : ℕ) (i : Fin ω.1.1) : Event (HI.Site d) (Link d) where
  time := ω.2 i - k
  jump x := (R6.dA (ω.1.2.2 i) (vP d x) : ℝ)
  flow := C86B.move (ω.1.2.2 i)

def events (ω : Hs d) (k : ℕ) := List.ofFn (record ω k)

def start (ω : Hs d) (x : HI.Site d) : ℝ := (vl ω (vP d x) 0).n

def frame (ω : Hs d) (k : ℕ) : Kernels (HI.Site d) (Link d) :=
  (fun x t => (vl ω (vP d x) (k+t)).n,
    fun e t => ∑ i, if (k : ℝ) < ω.2 i ∧ ω.2 i ≤ k+t
      then C86B.move (ω.1.2.2 i) e else 0)

theorem events_local (h₂ : 2 ≤ d) (hc : Can J ω) (h : Live P J ω) (k : ℕ) :
    ∀ a ∈ events ω k, a.Local Link.fst Link.snd := by
  intro a ha g
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  simpa only [record, h.free i, Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero,
    add_zero] using action_row h₂ _ (hc.gd i) (h.nonzero i) g

theorem events_cost (ω : Hs d) (k : ℕ) : cost (events ω k) ≤
    ∑ i, if (k : ℝ) < ω.2 i ∧ ω.2 i ≤ k+1 then (1:ℝ) else 0 := by
  refine le_trans (cost_le (events ω k) (fun _ => 1) ?_) ?_
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact move_mass _
  · simp only [intervalSum, events, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      record, sub_pos, sub_le_iff_le_add]
    simp only [add_comm (1:ℝ), le_refl]

theorem current_eq (ω : Hs d) (k : ℕ) (e : Link d) {t : ℝ} (ht : 0 ≤ t) :
    (bare (start ω) (events ω k)).2 e t = (frame ω k).2 e t := by
  simp only [bare, prefixAt_sub _ _ _ ht, frame, intervalSum, events, List.map_ofFn,
    Function.comp_apply, List.sum_ofFn, record, sub_pos, sub_le_iff_le_add, add_comm t (k:ℝ)]

theorem density_eq [NeZero J] (hc : Can J ω) (h : cls J ω) (k : ℕ) (x : HI.Site d)
    {t : ℝ} (ht : 0 ≤ t) :
    (bare (start ω) (events ω k)).1 x t = (frame ω k).1 x t := by
  have hv := vl_interval hc (x := vP d x) (add_nonneg (Nat.cast_nonneg k) ht)
    (fits_of_cons h.1 fun _ _ => trivial)
  have hj (i : Fin ω.1.1) : 0 < ω.2 i := (hc.tm i).1
  simp only [hj, true_and, dnx_eq] at hv
  have hh := congrArg (Int.cast : ℤ → ℝ) hv
  rw [Int.cast_sub, Int.cast_sum] at hh
  simp only [bare, start, prefixAt, events, List.map_ofFn, Function.comp_apply,
    List.sum_ofFn, record, sub_le_iff_le_add, add_comm t (k:ℝ), frame]
  rw [eq_comm, ← sub_eq_iff_eq_add']
  simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using hh

theorem frame_eq [NeZero J] (hc : Can J ω) (h : cls J ω) (k : ℕ) :
    SameCell (bare (start ω) (events ω k)) (frame ω k) :=
  fun _ ht _ => ⟨fun x => density_eq hc h k x ht, fun e => current_eq ω k e ht⟩

theorem frame_conserves [NeZero J] (h₂ : 2 ≤ d) (hc : Can J ω) (h : Live P J ω) (k : ℕ) :
    Conserves Link.fst Link.snd (frame ω k) :=
  (bare_conserves _ _ (start ω) _ (events_local h₂ hc h k)).congr (frame_eq hc h.closed k)

theorem frame_right (ω : Hs d) (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∀ x, ContinuousWithinAt ((frame ω k).1 x) (Set.Ici s) s) ∧
    (∀ e, ContinuousWithinAt ((frame ω k).2 e) (Set.Ici s) s) := by
  constructor
  · intro x
    have h : Tendsto (fun t : ℝ => k + t) (𝓝[≥] s) (𝓝[≥] ((k:ℝ) + s)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousWithinAt,
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_le_add (le_refl (k : ℝ)) (show s ≤ t from ht)
    apply (continuousWithinAt_const (b := (frame ω k).1 x s)).congr_of_eventuallyEq _ rfl
    filter_upwards [h.eventually (vl_right ω (vP d x) _)] with t ht
    exact congrArg (fun a : Letter => (a.n : ℝ)) ht
  · intro e
    apply (bare_right (start ω) (events ω k) s).2 e |>.congr_of_eventuallyEq _
      (current_eq ω k e hs).symm
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (current_eq ω k e (hs.trans ht)).symm

theorem frame_all [NeZero J] (h₂ : 2 ≤ d) {ν : Measure (HB d J)}
    (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ ∂ν, ∀ k : ℕ, Conserves Link.fst Link.snd (frame γ.1 k) := by
  filter_upwards [live_tilt P hν] with γ h
  exact frame_conserves h₂ γ.2 h

#print axioms events_local
#print axioms events_cost
#print axioms current_eq
#print axioms density_eq
#print axioms frame_eq
#print axioms frame_conserves
#print axioms frame_right
#print axioms frame_all
end FH.C86P.Physical
