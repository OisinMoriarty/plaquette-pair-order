/-
H.8. The time-dependent boundary of a cube in pmC. We retain the exterior
history on the torus. Only its straddling half-actions contribute. An interval
may touch either face, cross the seam, or include an integer-time action.
-/
import FH.C86B_Clock

open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {ω : Hs d} {e : ExB d J}
  {x : Pl d} {u : ℝ}

lemma inT_J (Q : Box) : inT Q J J ↔ inT Q J 0 := by
  rw [inT_ex, inT_ex]
  constructor
  · rintro ⟨k,h,k'⟩
    refine ⟨k+1, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k,h,k'⟩
    refine ⟨k-1, ?_, ?_⟩ <;> push_cast <;> linarith

lemma time_arc (hl : Q.len < J) (hu : 0 ≤ u) (hu' : u ≤ J) :
    inT Q J u ↔
    if inT Q J 0 then md J Q.t0 < u ∨ u < mdR J Q.t1
    else md J Q.t0 < u ∧ u < mdR J Q.t1 := by
  have a := md_pos (J := J) Q.t0
  have b := mdR_pos (J := J) Q.t1
  rcases hu.eq_or_lt with he | h
  · subst u
    split_ifs with hs
    · exact iff_of_true hs (.inr b.1)
    · exact iff_of_false hs fun q => (not_lt_of_ge a.1) q.1
  rcases hu'.eq_or_lt with he | h'
  · subst u
    rw [inT_J]
    split_ifs with hs
    · exact iff_of_true hs (.inl a.2)
    · exact iff_of_false hs fun q => (not_lt_of_ge b.2) q.2
  exact inT_iff Q hl h h'

lemma lower_out (hl : Q.len < J) : ¬ inT Q J (md J Q.t0) := by
  have a := md_pos (J := J) Q.t0
  rw [time_arc hl a.1 a.2.le]
  rcases arc Q hl with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [if_neg h']
    exact fun q => (lt_irrefl _ q.1)
  · rw [if_pos h']
    exact fun q => q.elim (lt_irrefl _) (fun k => by linarith)

lemma upper_out (hl : Q.len < J) : ¬ inT Q J (mdR J Q.t1) := by
  have b := mdR_pos (J := J) Q.t1
  rw [time_arc hl b.1.le b.2]
  rcases arc Q hl with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [if_neg h']
    exact fun q => (lt_irrefl _ q.2)
  · rw [if_pos h']
    exact fun q => q.elim (fun k => by linarith) (lt_irrefl _)

omit [NeZero J] in
lemma vl_zero (hc : Can J ω) (x : Pl d) : vl ω x 0 = ω.1.2.1 x :=
  vl_none fun i hi => absurd (hc.tm i).1 (not_lt_of_ge hi)

omit [NeZero J] in
lemma vm_top (hc : Can J ω) (x : Pl d) : vm ω x J = vl ω x J := by
  by_cases hs : ∃ i, ω.2 i < J ∧ R6.At ω x i
  · obtain ⟨i,p,q,k⟩ := last_ex (· < (J : ℝ)) hs
    rw [vm_last p q k, vl_last p.le q fun j _ => k j (hc.tm j).2]
  · push_neg at hs
    rw [vm_none hs, vl_none fun i _ => hs i (hc.tm i).2]

/-- The two time faces. Positive at entry, negative at exit. -/
def faces (Q : Box) (e : ExB d J) (x : Pl d) (u : ℝ) : ℤ :=
  (if md J Q.t0 < u then (e.1 x).n else 0) -
  (if mdR J Q.t1 ≤ u then (e.2.1 x).n else 0)

/-- Every action in the open time arc, including straddling events. -/
def timed (Q : Box) (J : ℕ) (ω : Hs d) (x : Pl d) (u : ℝ) : ℤ :=
  ∑ i, if inT Q J (ω.2 i) ∧ ω.2 i ≤ u then dnx ω x i else 0

/-- Prefix in the open time arc. The constant at a seam cancels in all
increments. Its value need not be determined by the exterior at one site. -/
theorem arc_prefix (hl : Q.len < J) (hc : Can J ω) (hk : Kin Q J e.1 e.2.1 ω)
    (hx : inS Q x) (hu : 0 ≤ u) (hu' : u ≤ J) :
    (if inT Q J u then (vl ω x u).n else 0) =
      timed Q J ω x u + faces Q e x u +
      (if inT Q J 0 then (ω.1.2.1 x).n else 0) := by
  obtain ⟨w0,w1⟩ := hk.2.1 x hx
  have a := md_pos (J := J) Q.t0
  have b := mdR_pos (J := J) Q.t1
  have ht : ∀ i, inT Q J (ω.2 i) ↔ _ :=
    fun i => inT_iff Q hl (hc.tm i).1 (hc.tm i).2
  have ht' := time_arc hl hu hu'
  unfold faces timed
  rcases arc Q hl with ⟨hs,hw⟩ | ⟨hs,hw⟩
  · simp only [if_neg hw] at ht ht' ⊢
    have hab : md J Q.t0 < mdR J Q.t1 := by rw [hs]; linarith [Q.hlen]
    have hc' : Fits ω x (Set.Ioo (md J Q.t0) (mdR J Q.t1)) :=
      fits_of_cons hk.1 fun i hi => ⟨hx,(ht i).2 hi⟩
    simp only [ht, ht', clipped hc hab hc' u, w0, w1]
    ring
  · simp only [if_pos hw] at ht ht' ⊢
    have hba : mdR J Q.t1 < md J Q.t0 := by linarith
    have hc1 : Fits ω x (Set.Ioo (md J Q.t0) J) :=
      fits_of_cons hk.1 fun i hi => ⟨hx,(ht i).2 (.inl hi.1)⟩
    have hc2 : Fits ω x (Set.Ioo 0 (mdR J Q.t1)) :=
      fits_of_cons hk.1 fun i hi => ⟨hx,(ht i).2 (.inr hi.2)⟩
    have eq : ∀ i, (if inT Q J (ω.2 i) ∧ ω.2 i ≤ u then dnx ω x i else 0) =
        (if (md J Q.t0 < ω.2 i ∧ ω.2 i < J) ∧ ω.2 i ≤ u then dnx ω x i else 0) +
        (if (0 < ω.2 i ∧ ω.2 i < mdR J Q.t1) ∧ ω.2 i ≤ u then dnx ω x i else 0) := by
      intro i
      have m := hc.tm i
      by_cases hp : md J Q.t0 < ω.2 i
      · simp [ht i, hp, not_lt_of_ge (hba.trans hp).le, m.2]
      · simp [ht i, hp, m.1]
    rw [Finset.sum_congr rfl fun i _ => eq i, Finset.sum_add_distrib,
      clipped hc a.2 hc1 u, clipped hc b.1 hc2 u, vm_top hc, hk.2.2 x ⟨hx,hw⟩,
      vl_zero hc, w0, w1]
    simp only [ht']
    rcases hu.eq_or_lt with he | h0
    · subst u
      simp [vl_zero hc, not_lt_of_ge a.1, b.1, not_le_of_gt b.1,
        not_le_of_gt (dpos (d := J))]
    rcases hu'.eq_or_lt with he | hJ
    · subst u
      simp [hk.2.2 x ⟨hx,hw⟩, a.2, b.2, not_lt_of_ge b.2, h0]
      ring
    simp only [h0, hJ, not_le_of_gt hJ, if_false, if_true, true_and, and_true]
    by_cases ha : md J Q.t0 < u
    · simp only [ha, not_lt_of_ge (hba.trans ha).le, true_or, if_true, if_false]
      ring
    · simp only [ha, false_or, if_false]
      ring

/-- The exterior prescription for a site in the base. A half-action
contributes its charge change precisely at its own time. -/
def boundary (Q : Box) (e : ExB d J) (x : Pl d) (u : ℝ) : ℝ :=
  if inS Q x then ((timed Q J e.2.2.1 x u + faces Q e x u : ℤ) : ℝ) else 0

/-- The proxy density read by the interior weight, before failed-site corrections. -/
def proxy (Q : Box) (J : ℕ) (ω : Hs d) (x : Pl d) (u : ℝ) : ℝ :=
  if inS Q x ∧ inT Q J u then ((vl ω x u).n : ℝ) else 0

/-- Spatially integrated exterior charge, normalized at the lower face. -/
def exterior (Q : Box) (e : ExB d J) (u : ℝ) : ℝ :=
  ∑ x, (boundary Q e x u - boundary Q e x (md J Q.t0))

/-- Interior prefix, evaluated using the actual list of matrix units. -/
def inside (Q : Box) (J : ℕ) (ω : Hs d) (x : Pl d) (u : ℝ) : ℝ :=
  ∑ i, if inA Q J (ω.2 i,ω.1.2.2 i) ∧ ω.2 i ≤ u then (dnx ω x i : ℝ) else 0

/-- A record in the kernel contains exactly the exterior actions. -/
def Matches (Q : Box) (e : ExB d J) (ω : Hs d) : Prop :=
  acs e.2.2.1 = (acs ω).filter fun a => ¬ inA Q J a

omit [NeZero J] in
lemma timed_split (hm : Matches Q e ω) (x : Pl d) (u : ℝ) :
    (timed Q J ω x u : ℝ) = (timed Q J e.2.2.1 x u : ℝ) + inside Q J ω x u := by
  let f : ℝ × Ac d → ℤ := fun a =>
    if inT Q J a.1 ∧ a.1 ≤ u then R6.dA a.2 x else 0
  have ez : timed Q J e.2.2.1 x u = ((acs e.2.2.1).map f).sum := by
    unfold timed acs
    rw [List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => by rw [dnx_eq]; rfl
  unfold Matches at hm
  rw [ez, hm, sum_acs]
  unfold timed inside
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f, decide_eq_true_eq, dnx_eq]
  by_cases hi : inA Q J (ω.2 i, ω.1.2.2 i)
  · simp [hi, hi.1]
  · simp [hi]

lemma no_site {a : Ac d} (hx : ∀ v ∈ uo a, v.1 ≠ x) : R6.dA a x = 0 := by
  unfold R6.dA
  have : tu a x = none := by
    rcases Option.eq_none_or_eq_some (tu a x) with h | ⟨p,h⟩
    · exact h
    · exact absurd rfl (hx _ (tu_mem h))
  rw [this]; rfl

omit [NeZero J] in
lemma outside_zero (hx : ¬ inS Q x) (ω : Hs d) (u : ℝ) : inside Q J ω x u = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [dnx_eq, no_site (x := x) (fun v hv he => hx (he ▸ hi.1.2 v hv)), Int.cast_zero]
  · rfl

/-- The proxy balance, simultaneous in both times, with a boundary depending
only on e. The interior term contains ordinary and prescribed units. -/
theorem proxy_balance (hl : Q.len < J) (hc : Can J ω) (hk : Kin Q J e.1 e.2.1 ω)
    (hm : Matches Q e ω) (x : Pl d) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ J) :
    proxy Q J ω x t - proxy Q J ω x s -
      (inside Q J ω x t - inside Q J ω x s) =
      boundary Q e x t - boundary Q e x s := by
  by_cases hx : inS Q x
  · have eq : ∀ u : ℝ, 0 ≤ u → u ≤ J → proxy Q J ω x u =
        inside Q J ω x u + boundary Q e x u +
          ((if inT Q J 0 then (ω.1.2.1 x).n else 0 : ℤ) : ℝ) := by
      intro u hu hu'
      have eq := congrArg (fun z : ℤ => (z : ℝ)) (arc_prefix (e := e) hl hc hk hx hu hu')
      simp only [proxy, boundary, hx, true_and, if_true, Int.cast_add, apply_ite Int.cast,
        Int.cast_zero] at eq ⊢
      rw [eq, timed_split hm]
      ring
    rw [eq t (hs.trans hst) ht, eq s hs (hst.trans ht)]
    ring
  · simp [proxy, boundary, hx, outside_zero hx]

end FH.C86B
#print axioms FH.C86B.inT_J
#print axioms FH.C86B.time_arc
#print axioms FH.C86B.lower_out
#print axioms FH.C86B.upper_out
#print axioms FH.C86B.vl_zero
#print axioms FH.C86B.vm_top
#print axioms FH.C86B.arc_prefix
#print axioms FH.C86B.timed_split
#print axioms FH.C86B.no_site
#print axioms FH.C86B.outside_zero
#print axioms FH.C86B.proxy_balance
