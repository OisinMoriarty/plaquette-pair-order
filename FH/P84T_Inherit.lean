import FH.P84T_Translate
noncomputable section
namespace P84T
open FH Classical Cut FH.RiskH.Translate
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W B : Window G}
  {F : FHG.Flag} {L : Names G} {k : Copy} {fee : ℝ}

namespace Cut

def inheritNames (C : Cut A W Q) (L : Names G) : Names C.after.graph :=
  Function.Embedding.trans ⟨old d J Q G,inj⟩ L

end Cut
namespace Exit
variable (X : Exit A W Q fee) {M : Window X.toCut.after.graph}

theorem transfer (s : Shield d J Q R) (e : Count d J Q G) (c : Copy) :
    A.touches (old d J Q G e) c R ↔ X.recut.touches e c R := by
  constructor
  · intro h
    obtain ⟨b,z⟩ := h
    exact ⟨b,by rw [X.same_visible s e c (Or.inl ⟨b,z⟩) b];exact z⟩
  intro h
  obtain ⟨b,z⟩ := h
  exact ⟨b,by rw [← X.same_visible s e c (Or.inr ⟨b,z⟩) b];exact z⟩

theorem link (s : Shield d J Q R) (w : Labels A B L R)
    (m : Labels X.recut M (X.toCut.inheritNames L) R)
    (i : Fin B.size) (j : Fin M.size) (v : wall A B i R)
    (h : B.src i = ((M.src j).1,old d J Q G (M.src j).2)) :
    Match 0 0 (localG A B) (localG X.recut M) i j := by
  have t := touches v
  rw [h] at t
  have r := (wall_iff _).mpr ((X.transfer s (M.src j).2 (M.src j).1).mp t)
  refine ⟨(w _ v).trans ?_,?_,?_,?_⟩
  · rw [m _ r,h];rfl
  · intro b
    rw [slide_zero,X.recut.tip_eq,A.tip_eq,h]
    exact X.same_visible s _ _ (Or.inl t) b
  · change _ = (G.edge (B.src i).2).ne
    rw [h];rfl
  · change _ = (G.edge (B.src i).2).pe
    rw [h];rfl

theorem pass_pairs (s : Shield d J Q R) (w : Labels A B L R)
    (m : Labels X.recut M (X.toCut.inheritNames L) R)
    (a : A.Covers B R) (b : X.recut.Covers M R) :
    Pairs R 0 0 (localG A B) (localG X.recut M) := by
  constructor
  · intro i h
    have l := touches (touching h)
    have u : ¬Both d J Q G (B.src i).2 := fun k => s.clear l false k.1
    obtain ⟨e,t⟩ := (kept_iff _).mpr u
    have z := (X.transfer s e (B.src i).1).mp (by rw [t];exact l)
    obtain ⟨j,p⟩ := Fold.available b z
    refine ⟨j,X.link s w m i j (touching h) ?_⟩
    simp [p,t]
  intro j h
  rw [zero_shift] at h
  have z := (X.transfer s (M.src j).2 (M.src j).1).mpr (touches (touching h))
  obtain ⟨i,t⟩ := Fold.available a z
  refine ⟨i,X.link s w m i j ?_ t⟩
  rw [wall_iff,t];exact z

theorem pass_caps (s : Shield d J Q R) (w : Labels A B L R)
    (m : Labels X.recut M (X.toCut.inheritNames L) R)
    (a : A.Covers B R) (b : X.recut.Covers M R) :
    (FHG.capsOf actual R (localG X.recut M)).Perm (FHG.capsOf actual R (localG A B)) := by
  have t := transport (X.pass_pairs s w m a b).chart
  rw [zero_shift,show move 0 0 = id from funext move_zero,List.map_id] at t
  exact t

#print axioms transfer
#print axioms link
#print axioms pass_pairs
#print axioms pass_caps
end Exit
end P84T
