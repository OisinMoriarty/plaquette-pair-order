/-
Read both one-sided limits by sampling away from a finite list. This
does not assume consistency of an arbitrary representative at a jump.
-/
import FH.P84S_Witness
import FH.CY_Before
open FH.PA FH.PB FH.R6 Filter Topology
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d] [NeZero J]

def ends (ω : Hs d) (x : Pl d) (t : ℝ) := (vm ω x t,vl ω x t)

theorem after_right (ω : HB d J) (x : Pl d) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, vl ω.1 x u = vl ω.1 x t := by
  have k : ∀ᶠ u in 𝓝[>] t, ∀ i, t < ω.1.2 i → u < ω.1.2 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases b : t < ω.1.2 i
    · exact ((eventually_lt_nhds b).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact Eventually.of_forall fun _ e => (b e).elim
  filter_upwards [k,eventually_mem_nhdsWithin] with u hu e
  change t < u at e
  exact (vl_const (ω:=ω) e.le (fun i hi h => (not_le.mpr (hu i hi) h).elim)).symm

theorem Sign.cont (σ : Sign) : Continuous σ.real := by
  cases σ <;> unfold Sign.real <;> fun_prop

theorem turn_left (j : ℤ) (t : ℝ) :
    Tendsto (Sign.turn j).real (𝓝[<] t) (𝓝[>] ((Sign.turn j).real t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((Sign.turn j).cont.tendsto t).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact sub_lt_sub_left (show u < t from hu) _

theorem turn_right (j : ℤ) (t : ℝ) :
    Tendsto (Sign.turn j).real (𝓝[>] t) (𝓝[<] ((Sign.turn j).real t)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((Sign.turn j).cont.tendsto t).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  exact sub_lt_sub_left (show t < u from hu) _

theorem Motion.ends_of_near (m : Motion) {ω ω' : HB d J} {x : Pl d} {t : ℝ}
    (e : ∀ᶠ u in 𝓝 t, u ≠ t → vl ω'.1 (m.pl x) (m.t.real u) = vl ω.1 x u) :
    ends ω'.1 (m.pl x) (m.t.real t) = m.pair (ends ω.1 x t) := by
  have lo : ∀ᶠ u in 𝓝[<] t, vl ω'.1 (m.pl x) (m.t.real u) = vm ω.1 x t := by
    filter_upwards [eventually_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds,
      FH.CY.before_left ω.1 x t] with u hu eu h
    exact (eu (show u < t from hu).ne).trans h
  have hi : ∀ᶠ u in 𝓝[>] t, vl ω'.1 (m.pl x) (m.t.real u) = vl ω.1 x t := by
    filter_upwards [eventually_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds,
      after_right ω x t] with u hu eu h
    exact (eu (show t < u from hu).ne').trans h
  unfold pair
  cases et : m.t with
  | keep =>
    simp only [et,Sign.real] at lo hi
    obtain ⟨u,p,q⟩ := ((FH.CY.before_left ω'.1 (m.pl x) t).and lo).exists
    obtain ⟨v,a,b⟩ := ((after_right ω' (m.pl x) t).and hi).exists
    exact Prod.ext (p.symm.trans q) (a.symm.trans b)
  | turn j =>
    rw [et] at lo hi
    obtain ⟨u,p,q⟩ := (((turn_right j t).eventually
      (FH.CY.before_left ω'.1 (m.pl x) _)).and hi).exists
    obtain ⟨v,a,b⟩ := (((turn_left j t).eventually
      (after_right ω' (m.pl x) _)).and lo).exists
    exact Prod.ext (p.symm.trans q) (a.symm.trans b)

/-- Removing the value at the test time itself suffices to avoid
an arbitrary finite collection of translated host times. -/
theorem avoid_times (t j : ℝ) (L : List ℝ) :
    ∀ᶠ u in 𝓝 t, u ≠ t → u - j ∉ L := by
  classical
  have h : ∀ᶠ u in 𝓝 t, ∀ s ∈ L.toFinset, u ≠ t → u ≠ s + j := by
    rw [eventually_all_finset]
    intro s _
    by_cases e : t = s + j
    · exact Eventually.of_forall fun u hu => by rwa [← e]
    exact (eventually_ne_nhds e).mono fun _ h _ => h
  exact h.mono fun u a ne hu => a _ (List.mem_toFinset.mpr hu) ne (sub_add_cancel u j).symm

end FH.P84S
#print axioms FH.P84S.after_right
#print axioms FH.P84S.Motion.ends_of_near
#print axioms FH.P84S.avoid_times
