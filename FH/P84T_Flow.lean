import FH.P84T_Keep
noncomputable section
namespace P84T
open FH Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

namespace Cut
variable (C : Cut A W Q)

theorem retained {e : Fin G.E} {b : Bool} {v : Out d J Q G}
    (t : addr G e b = v.val) : ∃ i, old d J Q G i = e := by
  rw [kept_iff]
  intro h
  apply v.property
  rw [← t]
  cases b
  · exact h.1
  · exact h.2

theorem crossed (v : New A W Q) (D : Cut A W Q) : Across d J Q G (W.src v.val).2 :=
  (D.cross_iff (touching v.property)).mpr v.property

include C in
theorem new_kept (v : New A W Q) : ∃ i, old d J Q G i = (W.src v.val).2 := by
  rw [kept_iff]
  exact fun h => crossed v C (iff_of_true h.1 h.2)

theorem vertices : Function.Bijective C.after.point := by
  refine ⟨C.after.injective,?_⟩
  have use (e : Count d J Q G) (b : Bool) :
      ∃ v, C.after.point v = C.target e b := ⟨C.after.idx e b,C.after.at_idx e b⟩
  rintro (v|v)
  · obtain ⟨e,h⟩ := A.live v.val
    have m : ∃ b, addr G e b = v.val := h.elim (fun r => ⟨false,r⟩) (fun r => ⟨true,r⟩)
    obtain ⟨b,t⟩ := m
    obtain ⟨i,rfl⟩ := retained (v:=v) t
    rw [← (C.out_iff i b v).mpr t]
    exact use i b
  · obtain ⟨i,z⟩ := C.new_kept v
    have k : ∃ b, hit d J Q (tip G (W.src v.val).2 b) := by
      obtain ⟨b,t⟩ := touching v.property
      exact ⟨b,(C.images (touching v.property) b).mpr t⟩
    obtain ⟨b,h⟩ := k
    rw [← (C.new_iff i b v).mpr ⟨z,h⟩]
    exact use i b

theorem out_sum {X : Type} [AddCommMonoid X] (v : Out d J Q G) (b : Bool) (f : Fin G.E → X) :
    (∑ i : Count d J Q G, @ite X (C.target i b = .inl v) (Classical.propDecidable _)
      (f (old d J Q G i)) 0) = ∑ e, if addr G e b = v.val then f e else 0 := by
  trans ∑ i : Count d J Q G, if addr G (old d J Q G i) b = v.val then f (old d J Q G i) else 0
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : C.target i b = .inl v
    · rw [if_pos h,if_pos ((C.out_iff i b v).mp h)]
    rw [if_neg h,if_neg (mt (C.out_iff i b v).mpr h)]
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => old d J Q G i)
    (fun i t => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp t).2⟩)
    (fun _ _ _ _ t => inj t) ?_ (fun _ _ => rfl)
  intro e he
  have t := (Finset.mem_filter.mp he).2
  obtain ⟨i,rfl⟩ := retained (v:=v) t
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,rfl⟩

theorem new_sum {X : Type} [AddCommMonoid X] (v : New A W Q) (b : Bool) (f : Fin G.E → X) :
    (∑ i : Count d J Q G, @ite X (C.target i b = .inr v) (Classical.propDecidable _)
      (f (old d J Q G i)) 0) = if hit d J Q (tip G (W.src v.val).2 b) then f (W.src v.val).2 else 0 := by
  obtain ⟨i,z⟩ := C.new_kept v
  rw [Finset.sum_eq_single i]
  · have r := (C.new_iff i b v).trans (and_iff_right z)
    by_cases h : C.target i b = .inr v
    · rw [if_pos h,if_pos (r.mp h),z]
    rw [if_neg h,if_neg (mt r.mpr h)]
  · intro k _ h
    exact if_neg fun t => h (inj (((C.new_iff k b v).mp t).1.trans z.symm))
  · exact fun t => False.elim (t (Finset.mem_univ i))

theorem old_flow (v : Out d J Q G) : C.after.rule (.inl v) := by
  have f (b : Bool) := C.out_sum v b (fun e => (G.edge e).ne)
  have p (b : Bool) := C.out_sum v b (fun e => (G.edge e).pe)
  have r := A.rule v.val
  refine ⟨(congrArg₂ (· - ·) (f true) (f false)).trans r.1,?_⟩
  rw [Finset.sum_add_distrib]
  have t := r.2
  rw [Finset.sum_add_distrib] at t
  exact (congrArg₂ (· + ·) (p true) (p false)).trans t

theorem new_flow (v : New A W Q) (X : Exit A W Q fee) :
    X.toCut.after.rule (.inr v) := by
  have f (b : Bool) := X.toCut.new_sum v b (fun e => (G.edge e).ne)
  have p (b : Bool) := X.toCut.new_sum v b (fun e => (G.edge e).pe)
  have a := X.cap_flow v.property
  refine ⟨(congrArg₂ (· - ·) (f true) (f false)).trans ?_,?_⟩
  · change _ = (cap A W Q v.val).dn - (0:ℤ)
    rw [a.1,sub_zero]
    have k := crossed v X.toCut
    unfold Across at k
    split_ifs <;> first | tauto | simp
  rw [Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) (p true) (p false)).trans ?_
  change _ = (cap A W Q v.val).dpar
  rw [a.2]
  have k := crossed v X.toCut
  unfold Across at k
  split_ifs <;> first | tauto | simp

#print axioms vertices
#print axioms out_sum
#print axioms new_sum
#print axioms old_flow
#print axioms new_flow
end Cut
end P84T
