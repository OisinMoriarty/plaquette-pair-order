/-
FH.W13_Count. Pathwise counts for one cube: the matrix units of a legal mark list are at most its edges, and the
half-actions of the wall control the charge of the straddling events.
-/
import FH.W13_Stages
import FH.C86B_Kernel
import FH.Marks_Spn
import FH.Proof_Half
import FH.H22_TileCount
import FH.CT_Wall
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.RiskH.Prim (kept heads spoke_head spn_card)

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J]

/-! ### units of a mark list -/
def units (G : Finset (MkB d J)) : Finset (MkB d J) := G.filter fun z => z.act.isSome = true

omit [NeZero d] [NeZero J] in
theorem units_card (G : Finset (MkB d J)) : (unB G).length = (units G).card := by
  have h : ∀ l : List (MkB d J), (l.filterMap MkB.act).length = (l.filter fun z => z.act.isSome).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => cases h : a.act <;> simp [h, ih]
  unfold unB units
  rw [h, ← List.toFinset_card_of_nodup ((Finset.nodup_toList G).filter _)]
  congr 1
  ext z
  simp

theorem unit_origin {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool} {z : MkB d J}
    (hz : z ∈ units (kept b ε hor Z ω χ)) : ∃ (k : Fin ω.1.1) (x : Sl d) (h : 0 < ω.2 k ∧ ω.2 k < J),
      x ∈ (Ysy b ε hor d).X (ω.1.2.1 k).1 ∧
      z = .un x ⟨ω.2 k,h⟩ (b.prox ((ω.1.2.1 k).2.1 x)) (b.prox ((ω.1.2.1 k).2.2 x)) (ω.1.2.1 k).1.src := by
  obtain ⟨hm,hu⟩ := Finset.mem_filter.1 hz
  have hm := (Finset.mem_filter.1 hm).1
  unfold mkB at hm
  dsimp only at hm
  rcases Finset.mem_union.1 hm with hm | hm
  · obtain ⟨k,_,hm⟩ := Finset.mem_biUnion.1 hm
    split_ifs at hm with h
    · obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.1 hm
      refine ⟨k,x,h,hx,?_⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image] at hm
      rcases hm with (((hm | hm) | ⟨l,_,hm | hm⟩) | hm) | ⟨p,_,hm⟩
      · exact hm
      · subst hm; cases hu
      · subst hm; cases hu
      · subst hm; cases hu
      · split_ifs at hm
        · obtain ⟨l,_,rfl⟩ := Finset.mem_image.1 hm; cases hu
        · simp at hm
      · subst hm; cases hu
    · simp at hm
  · obtain ⟨c,_,hm⟩ := Finset.mem_biUnion.1 hm
    split_ifs at hm
    all_goals first
      | (simp at hm; done)
      | (simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hm
         rcases hm with (hm | hm) | ⟨l,_,hm | hm | hm⟩ <;> (subst hm; cases hu))

theorem kept_units {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
    (hc : cfg b ε hor d J Z ω) :
    (units (kept b ε hor Z ω χ)).card ≤ (heads (kept b ε hor Z ω χ)).card := by
  choose k x h hx e using fun z (hz : z ∈ units (kept b ε hor Z ω χ)) => unit_origin hz
  refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ units (kept b ε hor Z ω χ) then
    .ed (cellR (x z hz, ω.2 (k z hz))) (3 * (k z hz : ℕ), x z hz, 0) true else z) (fun z hz => ?_) (fun z hz z' hz' he => ?_)
  · have hz : z ∈ units (kept b ε hor Z ω χ) := hz
    simp only [dif_pos hz]
    exact spoke_head hc (k z hz) (hx z hz) χ
  · have hz : z ∈ units (kept b ε hor Z ω χ) := hz
    have hz' : z' ∈ units (kept b ε hor Z ω χ) := hz'
    simp only [dif_pos hz, dif_pos hz', MkB.ed.injEq, Prod.mk.injEq] at he
    have h1 : k z hz = k z' hz' := Fin.ext (by omega)
    have h2 := he.2.1.2.1
    rw [e z hz, e z' hz']
    simp only [h1, h2]

/-- **units ≤ edges** for the spans of the starting family -/
theorem spn_units {X : Finset (RC d J)} {G : Finset (MkB d J)} {κ g : ℝ}
    (hs : Spn (famC (F0B b ε P hor d J κ g)) X G) : (unB G).length ≤ (pmC d J P hor).kE G := by
  obtain ⟨I,h,hd,rfl⟩ := hs
  rw [units_card]
  let m := fun p : (Σ a : (famC (F0B b ε P hor d J κ g)).ι, ((famC (F0B b ε P hor d J κ g)).lab a).Θ₀) =>
    ((famC (F0B b ε P hor d J κ g)).lab p.1).marks p.2
  have dj : ∀ p ∈ I, ∀ p' ∈ I, p ≠ p' → Disjoint (heads (m p)) (heads (m p')) := by
    intro p hp p' hp' hn
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    have a1 := F0B_inside b ε P hor d J κ g p.1 p.2 z (Finset.mem_filter.1 hz).1
    have a2 := F0B_inside b ε P hor d J κ g p'.1 p'.2 z (Finset.mem_filter.1 hz').1
    exact (Finset.disjoint_left.1 (hd p hp p' hp' hn) a1) a2
  have e1 : units (I.biUnion m) = I.biUnion fun p => units (m p) := Finset.filter_biUnion _ _ _
  have e2 : heads (I.biUnion m) = I.biUnion fun p => heads (m p) := Finset.filter_biUnion _ _ _
  change (units (I.biUnion m)).card ≤ (heads (I.biUnion m)).card
  rw [e1, e2, Finset.card_biUnion dj]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨w,G',s,y,hy⟩ := (h p hp).2
  have he : (if cfg b ε hor d J p.1.1 p.2.1 then f0 b ε P hor d J κ p.1.1 w.1 p.2.1 y else 0) ≠ 0 := hy
  have hc : cfg b ε hor d J p.1.1 p.2.1 := by
    by_contra h
    exact he (if_neg h)
  exact kept_units (χ := (orient p.2).2) hc

/-! ### straddling events -/
theorem dA_two (a : Ac d) (x : Pl d) : |((dA a x : ℤ) : ℝ)| ≤ 2 := by
  have h : |dA a x| ≤ 2 := by
    unfold R6.dA
    cases tu a x with
    | none => simp
    | some p =>
      obtain ⟨p,q⟩ := p
      cases p <;> cases q <;> simp [Letter.n]
  exact_mod_cast h

theorem dA_site {a : Ac d} {x : Pl d} (h : dA a x ≠ 0) : ∃ u ∈ uo a, u.1 = x := by
  by_contra hn
  push_neg at hn
  exact h (FH.C86B.no_site hn)

omit [NeZero J] in
theorem uo_two {a : Ac d} (hg : gd a) : (uo a).length ≤ 2 := by
  cases a with
  | inr p => obtain ⟨x,a,a',s,rfl⟩ := hg; simp [uo]
  | inl e =>
    obtain ⟨e,he⟩ := e
    cases e <;> simp [uo, FreeEvent.units]

/-- total charge change of one action -/
theorem dA_total {a : Ac d} (hg : gd a) (S : Finset (Pl d)) : ∑ x ∈ S, |((dA a x : ℤ) : ℝ)| ≤ 4 := by
  let T := ((uo a).map (·.1)).toFinset
  have hT : (T.card : ℝ) ≤ 2 := by
    have := (List.toFinset_card_le ((uo a).map (·.1))).trans ((List.length_map (f := (·.1)) (as := uo a)).le.trans (uo_two hg))
    exact Nat.cast_le_ofNat.2 this
  calc
    _ ≤ ∑ x ∈ S, if x ∈ T then (2:ℝ) else 0 := Finset.sum_le_sum fun x _ => by
      split_ifs with h
      · exact dA_two a x
      · rw [show dA a x = 0 by
          by_contra h0
          obtain ⟨u,hu,rfl⟩ := dA_site h0
          exact h (List.mem_toFinset.2 (List.mem_map_of_mem hu))]
        simp
    _ = ((S.filter (· ∈ T)).card : ℝ) * 2 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * 2 := by
      gcongr
      exact fun x hx => (Finset.mem_filter.1 hx).2
    _ ≤ 4 := by linarith

theorem dA_mark {a : Ac d} (hg : gd a) (hm : isMk a = true) (S : Finset (Pl d)) :
    ∑ x ∈ S, |((dA a x : ℤ) : ℝ)| ≤ 2 := by
  cases a with
  | inl e => cases hm
  | inr p =>
    obtain ⟨x,a,a',s,rfl⟩ := hg
    refine le_trans (Finset.sum_le_sum (g := fun y => if y = x then (2:ℝ) else 0) fun y _ => ?_) ?_
    · dsimp only
      split_ifs with h
      · exact dA_two _ y
      · rw [FH.C86B.no_site (x := y) (by simp [uo, Ne.symm h])]; simp
    · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num

/-- a straddling event has only one site inside -/
theorem dA_straddle {Q : Box} {a : Ac d} (hg : gd a) (ho : ∃ v ∈ uo a, ¬ inS Q v.1) :
    ∑ x ∈ bs Q d, |((dA a x : ℤ) : ℝ)| = |((∑ x ∈ bs Q d, dA a x : ℤ) : ℝ)| := by
  obtain ⟨v,hv,hv'⟩ := ho
  have one : ∀ x ∈ bs Q d, ∀ y ∈ bs Q d, dA a x ≠ 0 → dA a y ≠ 0 → x = y := by
    intro x hx y hy h h'
    obtain ⟨p,hp,rfl⟩ := dA_site h
    obtain ⟨q,hq,rfl⟩ := dA_site h'
    have n1 : p ≠ v := fun e => hv' (e ▸ mem_bs.1 hx)
    have n2 : q ≠ v := fun e => hv' (e ▸ mem_bs.1 hy)
    by_contra n3
    have n3 : p ≠ q := fun e => n3 (by rw [e])
    have c : ({p,q,v} : Finset _).card ≤ (uo a).toFinset.card := Finset.card_le_card (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact List.mem_toFinset.2 (by assumption))
    rw [Finset.card_eq_three.2 ⟨p,q,v,n3,n1,n2,rfl⟩] at c
    have := c.trans ((List.toFinset_card_le _).trans (uo_two hg))
    omega
  by_cases h : ∃ x ∈ bs Q d, dA a x ≠ 0
  · obtain ⟨x,hx,h⟩ := h
    have z : ∀ y ∈ bs Q d, y ≠ x → dA a y = 0 := fun y hy hn => by
      by_contra h'
      exact hn (one y hy x hx h' h)
    rw [Finset.sum_eq_single_of_mem x hx z, Finset.sum_eq_single_of_mem x hx fun y hy hn => by rw [z y hy hn]; simp]
  · push_neg at h
    rw [Finset.sum_eq_zero h, Finset.sum_eq_zero fun x hx => by rw [h x hx]; simp]
    simp

theorem wall_charge {Q : Box} (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (hd : 2 ≤ d) {e : ExB d J} {ω : Hs d}
    (hc : Can J ω) (hm : FH.C86B.Matches Q e ω) :
    ∑ i, (if inT Q J (ω.2 i) ∧ ¬ inA Q J (ω.2 i,ω.1.2.2 i) then ∑ x ∈ bs Q d, |((dA (ω.1.2.2 i) x : ℤ) : ℝ)| else 0) ≤
      2 * ((rcB Q e).acts.length : ℝ) := by
  obtain ⟨f,f1,f2,f3⟩ := hlf_ex (J := J) Q h1 h2 hd
  have two : ∀ l : List Action, |((sumDn l : ℤ) : ℝ)| ≤ 2 * l.length := by
    intro l
    have h : |sumDn l| ≤ 2 * l.length := by
      unfold sumDn
      induction l with
      | nil => simp
      | cons a l ih =>
        have : |a.u.dn| ≤ 2 := by
          unfold Unit1.dn
          cases a.u.a <;> cases a.u.a' <;> simp [Letter.n]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        refine (abs_add_le _ _).trans ?_
        push_cast
        linarith
    exact_mod_cast h
  have len : ((rcB Q e).acts.length : ℝ) = ∑ i, if ¬ inA Q J (ω.2 i,ω.1.2.2 i) then ((f (ω.2 i,ω.1.2.2 i)).length : ℝ) else 0 := by
    rw [f1 e, List.length_flatMap, hm]
    have := sum_acs ω (fun a => decide (¬ inA Q J a)) fun a => ((f a).length : ℤ)
    have t := congrArg (fun z : ℤ => (z:ℝ)) this
    push_cast [List.map_map] at t
    simp only [decide_eq_true_eq] at t
    rw [← t, Nat.cast_list_sum, List.map_map]
    rfl
  rw [len, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : inA Q J (ω.2 i,ω.1.2.2 i)
  · simp [h]
  · by_cases ht : inT Q J (ω.2 i)
    · rw [if_pos ⟨ht,h⟩, if_pos h]
      have ho : ∃ v ∈ uo (ω.1.2.2 i), ¬ inS Q v.1 := by
        by_contra hn
        push_neg at hn
        exact h ⟨ht,hn⟩
      rw [dA_straddle (hc.gd i) ho, ← f3 (ω.2 i,ω.1.2.2 i) (hc.gd i) ht h]
      exact two _
    · rw [if_neg fun q => ht q.1, if_pos h]
      positivity

#print axioms spn_units
#print axioms dA_total
#print axioms wall_charge
end FH.W13.Phys
