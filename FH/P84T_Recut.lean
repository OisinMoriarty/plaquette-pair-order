import FH.P84T_Flow
noncomputable section
namespace P84T
open FH Classical Cut
open FHG.Anchor (Copy)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

theorem hit_of_same {x y : FHG.Node} (s : x.site = y.site) (t : x.time = y.time)
    (h : hit d J Q y) : hit d J Q x := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,?_⟩
  simp only [FHG.Node.In,image_site,image_time,s,t] at *
  exact h

namespace Cut
variable (C : Cut A W Q)

def nextWind (e : Count d J Q G) (b : Bool) : Copy :=
  match C.target e b with
  | .inl _ => A.wind (old d J Q G e) b
  | .inr i => home d J (cap A W Q i.val) - (W.src i.val).1

theorem addrAfter (e : Count d J Q G) (b : Bool) :
    C.after.point (addr C.after.graph e b) = C.target e b := by
  cases b <;> exact C.after.at_idx _ _

theorem single_after (v : Place A W Q) (x t l r s j)
    (hv : vertex A W Q v = .phys x t l r s (some j))
    (e f : Count d J Q G) (b c : Bool)
    (he : C.target e b = v) (hf : C.target f c = v) : e = f ∧ b = c := by
  cases v with
  | inl v =>
    obtain ⟨h,p⟩ := A.single _ x t l r s j hv _ _ b c ((C.out_iff e b v).mp he) ((C.out_iff f c v).mp hf)
    exact ⟨inj h,p⟩
  | inr v =>
    obtain ⟨a,h⟩ := (C.new_iff e b v).mp he
    obtain ⟨p,k⟩ := (C.new_iff f c v).mp hf
    refine ⟨inj (a.trans p.symm),?_⟩
    have m := not_both e
    rw [a] at m
    cases b <;> cases c
    · rfl
    · exact False.elim (m ⟨h,k⟩)
    · exact False.elim (m ⟨k,h⟩)
    · rfl

end Cut
namespace Exit
variable (X : Exit A W Q fee)

theorem ends_after (e : Count d J Q G) (b : Bool) :
    let x := image d J (X.toCut.nextWind e b) (tip X.toCut.after.graph e b)
    let o := orig G (old d J Q G e) b
    x.site = o.1 ∧ |x.time-o.2| ≤ 1+η/2 ∧ FHGR.U.EndH x o := by
  dsimp only
  rw [Plan.at_tip]
  change let x := image d J (X.toCut.nextWind e b) (vertex A W Q (X.toCut.target e b))
         let o := orig G (old d J Q G e) b
         x.site = o.1 ∧ |x.time-o.2| ≤ 1+η/2 ∧ FHGR.U.EndH x o
  unfold nextWind
  cases t : X.toCut.target e b with
  | inl v =>
    have m := A.ends (old d J Q G e) b
    have h := (X.toCut.out_iff e b v).mp t
    have s : tip G (old d J Q G e) b = G.node v.val := congrArg G.node h
    rw [s] at m
    exact m
  | inr v =>
    obtain ⟨u,h⟩ := (X.toCut.new_iff e b v).mp t
    obtain ⟨s,t,k⟩ := X.cap_end v.property b h
    rw [u]
    exact end_unshift (W.src v.val).1 (orig G (W.src v.val).2 b) s t k

include X in
theorem distinct (v w : Place A W Q)
    (p : (vertex A W Q v).isPhys = true) (r : (vertex A W Q w).isPhys = true)
    (s : (vertex A W Q v).site = (vertex A W Q w).site)
    (t : (vertex A W Q v).time = (vertex A W Q w).time) : v = w := by
  rcases v with v|v <;> rcases w with w|w
  · exact congrArg Sum.inl (Subtype.ext (by by_contra h; exact A.dist _ _ h p r s t))
  · exact False.elim (v.property (hit_of_same s t (reduced_hit (X.cap_inside w.property))))
  · exact False.elim (w.property (hit_of_same s.symm t.symm (reduced_hit (X.cap_inside v.property))))
  · exact congrArg Sum.inr (Subtype.ext (X.cap_separate v.property w.property s t))

def recut : Fold d J X.toCut.after.graph where
  wind := X.toCut.nextWind
  dom v := by
    change Origin d J (vertex A W Q (X.toCut.after.point v))
    cases X.toCut.after.point v with
    | inl v => exact A.dom v.val
    | inr v => exact origin X.hd X.hj _
  lab e := A.lab (old d J Q G e)
  kind e := A.kind (old d J Q G e)
  ends e b := by
    have k : orig X.toCut.after.graph e b = orig G (old d J Q G e) b := by cases b <;> rfl
    rw [k]
    exact X.ends_after e b
  legal v := by
    change Legal (vertex A W Q (X.toCut.after.point v))
    cases X.toCut.after.point v with
    | inl v => exact A.legal v.val
    | inr v => exact legal_image _ _ (X.cap_legal v.property)
  single v x t l r s j hv e f b c he hf :=
    X.toCut.single_after (X.toCut.after.point v) x t l r s j hv e f b c
      (by rw [← X.toCut.addrAfter,he]) (by rw [← X.toCut.addrAfter,hf])
  dist v w h p r s t := h (X.toCut.after.injective (X.distinct _ _ p r s t))
  rule v := by
    apply (X.toCut.after.local_rule v).mpr
    cases X.toCut.after.point v with
    | inl v => exact X.toCut.old_flow v
    | inr v => exact new_flow v X
  live := X.toCut.after.live

theorem charge (t : ℝ) (hc : ∀ e, t ≤ (G.edge e).charge) :
    ∀ e, t ≤ (X.toCut.after.graph.edge e).charge := fun e => hc (old d J Q G e)

#print axioms Cut.single_after
#print axioms ends_after
#print axioms distinct
#print axioms recut
#print axioms charge
end Exit
end P84T
