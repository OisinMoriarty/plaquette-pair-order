import FH.P84T_Shield
noncomputable section
namespace P84T
open FH Classical Cut
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W : Window G} {fee : ℝ}

theorem Shield.of_far {x y : V3} {u v w : ℝ} (l : Q.set ⊆ Q3 x u) (k : R.set ⊆ Q3 y v)
    (a : ¬ P84R.Near d J y x w) (b : u+v+8 ≤ w) : Shield d J Q R := by
  rintro n ⟨c,p⟩ ⟨z,m,t⟩
  apply a
  have h : FHG.pt (image d J c n) = P84R.move d J c (FHG.pt n) := by
    simp [P84R.move,FHG.pt,image_site,image_time,space,clock]
  have i : FHG.pt (image d J c n) ∈ Q3 x u :=
    l (RiskF.inside_set p.1 p.2.1.le p.2.2.le)
  rw [h] at i
  have j := (P84R.move_box d J (-c)).mpr i
  rw [P84R.move_add,neg_add_cancel,P84R.move_zero] at j
  exact ⟨-c,RiskF.spot_add (RiskF.spot_swap (RiskF.spot_add t (k m) le_rfl)) j (by linarith)⟩

namespace Exit
variable (X : Exit A W Q fee)
    {M : Window X.toCut.after.graph}

theorem match_old (s : Shield d J Q R) (i : Fin W.size) (j : Fin M.size)
    (v : wall A W i R) (r : i.val = j.val)
    (h : W.src i = ((M.src j).1,old d J Q G (M.src j).2)) :
    Match 0 0 (localG A W) (localG X.recut M) i j := by
  have t := touches v
  rw [h] at t
  refine ⟨r,?_,?_,?_⟩
  · intro b
    rw [slide_zero,X.recut.tip_eq,A.tip_eq,h]
    exact X.same_visible s _ _ (Or.inl t) b
  · change _ = (G.edge (W.src i).2).ne
    rw [h];rfl
  · change _ = (G.edge (W.src i).2).pe
    rw [h];rfl

theorem protected_pairs (s : Shield d J Q R) (z : A.Covers W R)
    (l : Holds M X.toCut.reserve) :
    Pairs R 0 0 (localG A W) (localG X.recut M) := by
  constructor
  · intro i h
    have a := touches (touching h)
    have m : ¬Both d J Q G (W.src i).2 := fun k => s.clear a false k.1
    obtain ⟨e,t⟩ := (kept_iff _).mpr m
    obtain ⟨j,r,u⟩ := l i ((W.src i).1,e) (by unfold reserve; simp [t])
    refine ⟨j,X.match_old s i j (touching h) r ?_⟩
    rw [u]
    simp [t]
  intro j h
  rw [zero_shift] at h
  have a := touches (touching h)
  obtain ⟨b,k⟩ := a
  have e := X.same_visible s (M.src j).2 (M.src j).1 (Or.inr ⟨b,k⟩) b
  rw [e] at k
  obtain ⟨i,t⟩ := Fold.available z ⟨b,k⟩
  obtain ⟨j',r,u⟩ := l i (M.src j) t
  have eq := M.src.injective u
  subst j'
  refine ⟨i,X.match_old s i j ⟨b,?_⟩ r t⟩
  rw [A.tip_eq,t]
  exact k

theorem protected_caps (s : Shield d J Q R) (z : A.Covers W R)
    (l : Holds M X.toCut.reserve) :
    (FHG.capsOf actual R (localG X.recut M)).Perm (FHG.capsOf actual R (localG A W)) := by
  have p := transport (X.protected_pairs s z l).chart
  rw [zero_shift,show RiskH.Translate.move 0 0 = id from funext move_zero,List.map_id] at p
  exact p

theorem preserve (z : Wide A W) :
    ∃ M : Window X.toCut.after.graph, Wide X.recut M ∧
      ∀ R : Box, Inner d J R → Shield d J Q R →
        (FHG.capsOf actual R (localG X.recut M)).Perm (FHG.capsOf actual R (localG A W)) := by
  obtain ⟨M,h,l⟩ := X.toCut.window X.recut
  exact ⟨M,h,fun _ a s => X.protected_caps s (z.cover a) l⟩

#print axioms Shield.of_far
#print axioms protected_pairs
#print axioms protected_caps
#print axioms preserve
end Exit
end P84T
