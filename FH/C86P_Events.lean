/-
H.8(b), bare events.  No sorting, distinctness, or positivity is needed
after encoding the actual jumps.  A sample at an event includes its jump.
The current primitive is pinned at zero, so only (0,t] contributes for t ≥ 0.
-/
import FH.Q84M_Times

open Filter Topology MeasureTheory
noncomputable section
namespace FH.C86P

variable {V E ι : Type*}

/-- The two first kernels are the density sample and the real current
primitive, i.e. after removing the factor i from the z coefficient. -/
abbrev Kernels (V E : Type*) := (V → ℝ → ℝ) × (E → ℝ → ℝ)

def prefixAt (a : ι → ℝ) (u : ι → ℝ) (l : List ι) (t : ℝ) : ℝ :=
  (l.map fun i => if u i ≤ t then a i else 0).sum

def intervalSum (a : ι → ℝ) (u : ι → ℝ) (l : List ι) (s t : ℝ) : ℝ :=
  (l.map fun i => if s < u i ∧ u i ≤ t then a i else 0).sum

theorem prefixAt_sub (a : ι → ℝ) (u : ι → ℝ) (l : List ι) {s t : ℝ} (hst : s ≤ t) :
    prefixAt a u l t - prefixAt a u l s = intervalSum a u l s t := by
  induction l with
  | nil => simp [prefixAt, intervalSum]
  | cons i l ih =>
    have e : (if u i ≤ t then a i else 0) - (if u i ≤ s then a i else 0) =
        if s < u i ∧ u i ≤ t then a i else 0 := by
      rcases le_or_gt (u i) s with h | h
      · simp [h, h.trans hst, not_lt.mpr h]
      · simp [h, not_le.mpr h]
    simp only [prefixAt, intervalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_sub_add_comm, ih, e]

theorem prefixAt_right (a : ι → ℝ) (u : ι → ℝ) (l : List ι) (s : ℝ) :
    ContinuousWithinAt (prefixAt a u l) (Set.Ici s) s := by
  induction l with
  | nil => exact continuousWithinAt_const (b := (0 : ℝ))
  | cons i l ih =>
    have e : ContinuousWithinAt (fun t => if u i ≤ t then a i else 0) (Set.Ici s) s := by
      rcases le_or_gt (u i) s with h | h
      · refine (continuousWithinAt_const (b := a i)).congr_of_eventuallyEq ?_ (if_pos h)
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact if_pos (h.trans ht)
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (if_neg (not_le.mpr h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht
        exact if_neg (not_le.mpr ht)
    exact e.add ih

/-- A record of an event with its actual density jump and signed link flow.
Changes can include sites that are temporarily in failed states. -/
structure Event (V E : Type*) where
  time : ℝ
  jump : V → ℝ
  flow : E → ℝ

def bare (q : V → ℝ) (l : List (Event V E)) : Kernels V E :=
  (fun x t => q x + prefixAt (fun a => a.jump x) Event.time l t,
   fun e t => prefixAt (fun a => a.flow e) Event.time l t -
              prefixAt (fun a => a.flow e) Event.time l 0)

theorem bare_density (q : V → ℝ) (l : List (Event V E)) (x : V)
    {s t : ℝ} (hst : s ≤ t) :
    (bare q l).1 x t - (bare q l).1 x s =
      intervalSum (fun a => a.jump x) Event.time l s t := by
  simp only [bare, add_sub_add_left_eq_sub]
  exact prefixAt_sub _ _ _ hst

theorem bare_current (q : V → ℝ) (l : List (Event V E)) (e : E)
    {s t : ℝ} (hst : s ≤ t) :
    (bare q l).2 e t - (bare q l).2 e s =
      intervalSum (fun a => a.flow e) Event.time l s t := by
  simp only [bare, sub_sub_sub_cancel_right]
  exact prefixAt_sub _ _ _ hst

theorem bare_right (q : V → ℝ) (l : List (Event V E)) (s : ℝ) :
    (∀ x, ContinuousWithinAt ((bare q l).1 x) (Set.Ici s) s) ∧
    (∀ e, ContinuousWithinAt ((bare q l).2 e) (Set.Ici s) s) :=
  ⟨fun x => continuousWithinAt_const.add
      (prefixAt_right (fun a => a.jump x) Event.time l s),
   fun e => (prefixAt_right (fun a => a.flow e) Event.time l s).sub
      continuousWithinAt_const⟩

variable [Fintype V] [Fintype E] (src dst : E → V)

/-- Positive arrival convention. -/
def Event.Local (a : Event V E) : Prop :=
  ∀ g : V → ℝ, ∑ x, g x * a.jump x = ∑ e, (g (dst e) - g (src e)) * a.flow e

theorem Event.local_of_div [DecidableEq V] (a : Event V E)
    (h : ∀ x, a.jump x = ∑ e, a.flow e *
      ((if dst e = x then 1 else 0) - if src e = x then 1 else 0)) :
    a.Local src dst := by
  intro g
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have aux (x : V) : g x * (a.flow e *
      ((if dst e = x then 1 else 0) - if src e = x then 1 else 0)) =
      (if dst e = x then g x * a.flow e else 0) -
       if src e = x then g x * a.flow e else 0 := by
    split_ifs <;> ring
  simp only [aux, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The linear functional used for the Ward variation. A constant
exterior contributes its value times the zeroth coefficient. -/
def defect (K : Kernels V E) (g : V → ℝ) (s t : ℝ) : ℝ :=
  ∑ x, g x * (K.1 x t - K.1 x s) -
  ∑ e, (g (dst e) - g (src e)) * (K.2 e t - K.2 e s)

def Conserves (K : Kernels V E) : Prop :=
  ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 → defect src dst K g s t = 0

theorem interval_row (l : List (Event V E)) (h : ∀ a ∈ l, a.Local src dst)
    (g : V → ℝ) (s t : ℝ) :
    ∑ x, g x * intervalSum (fun a => a.jump x) Event.time l s t =
    ∑ e, (g (dst e) - g (src e)) * intervalSum (fun a => a.flow e) Event.time l s t := by
  induction l with
  | nil => simp [intervalSum]
  | cons a l ih =>
    have ha := h a List.mem_cons_self g
    specialize ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases ht : s < a.time ∧ a.time ≤ t
    · simp only [intervalSum, List.map_cons, List.sum_cons, if_pos ht, mul_add,
        Finset.sum_add_distrib] at ih ⊢
      rw [ha, ih]
    · simpa only [intervalSum, List.map_cons, List.sum_cons, if_neg ht, zero_add] using ih

/-- H11 for arbitrary real endpoints and every row, path by path. -/
theorem bare_interval (q : V → ℝ) (l : List (Event V E))
    (h : ∀ a ∈ l, a.Local src dst) (g : V → ℝ) {s t : ℝ} (hst : s ≤ t) :
    ∑ x, g x * ((bare q l).1 x t - (bare q l).1 x s) =
    ∑ e, (g (dst e) - g (src e)) * ((bare q l).2 e t - (bare q l).2 e s) := by
  simp only [bare_density q l _ hst, bare_current q l _ hst]
  exact interval_row src dst l h g s t

theorem bare_conserves (q : V → ℝ) (l : List (Event V E))
    (h : ∀ a ∈ l, a.Local src dst) : Conserves src dst (bare q l) :=
  fun g _ _ _ hst _ => sub_eq_zero.mpr (bare_interval src dst q l h g hst)

#print axioms prefixAt_sub
#print axioms prefixAt_right
#print axioms bare_density
#print axioms bare_current
#print axioms bare_right
#print axioms Event.local_of_div
#print axioms interval_row
#print axioms bare_interval
#print axioms bare_conserves
end FH.C86P
