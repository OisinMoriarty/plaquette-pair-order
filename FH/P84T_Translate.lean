import FH.P84T_Orbit
noncomputable section
namespace P84T
open FH Classical Cut FH.RiskH.Translate
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W M : Window G}
  {F : FHG.Flag} {L : Names G} {k : Copy}

def shifted (d J : ℕ) (k : Copy) := shift (space d k) (clock J k)
def moved (d J : ℕ) (k : Copy) := relocate (space d k) (clock J k)

theorem moved_center (F : FHG.Flag) : (moved d J k F).x = P84R.move d J k F.x := by
  ext <;> simp [moved,relocate,point,space,clock,P84R.move]

theorem Reads.moved (r : Reads F Q) (k : Copy) :
    Reads (P84T.moved d J k F) (shifted d J k Q) := by
  obtain ⟨ph,u,v,h,w,rfl⟩ := r
  exact ⟨phase (space d k) ph,u,v,h,w,(placement _ _ _ _ _ _).symm⟩

theorem image_mem (v : FHG.Node) (k : Copy) :
    (image d J k v).In (shifted d J k Q) ↔ v.In Q := by
  rw [FHG.Node.In,image_site,image_time,shifted,site,t1]
  simp [shift,FHG.Node.In]

theorem Fold.end_shift (A : Fold d J G) (e : Fin G.E) (c k : Copy) (b : Bool) :
    A.endAt e (k+c) b = image d J k (A.endAt e c b) := by
  rw [endAt,add_assoc,image_add]; rfl

theorem Fold.touch_shift (A : Fold d J G) (e : Fin G.E) (c k : Copy) :
    A.touches e (k+c) (shifted d J k Q) ↔ A.touches e c Q := by
  simp only [Fold.touches,A.end_shift,image_mem]

theorem wall_iff (i : Fin W.size) : wall A W i Q ↔ A.touches (W.src i).2 (W.src i).1 Q := by
  simp only [wall,Fold.touches,A.tip_eq]

namespace Labels

theorem matched (w : Labels A W L Q) (m : Labels A M L (shifted d J k Q))
    (i : Fin W.size) (j : Fin M.size) (v : wall A W i Q)
    (h : M.src j = (k + (W.src i).1,(W.src i).2)) :
    Match (space d k) (clock J k) (localG A W) (localG A M) i j := by
  have u : wall A M j (shifted d J k Q) := by
    rw [wall_iff,h]
    exact (A.touch_shift _ _ _).mpr (touches v)
  refine ⟨(w _ v).trans ?_,?_,?_,?_⟩
  · rw [m _ u,h]
  · intro b
    rw [A.tip_eq,A.tip_eq,h]
    exact A.end_shift _ _ _ _
  · change (G.edge (M.src j).2).ne = _
    rw [h];rfl
  · change (G.edge (M.src j).2).pe = _
    rw [h];rfl

theorem pairs (w : Labels A W L Q) (m : Labels A M L (shifted d J k Q))
    (a : A.Covers W Q) (b : A.Covers M (shifted d J k Q)) :
    Pairs Q (space d k) (clock J k) (localG A W) (localG A M) := by
  constructor
  · intro i h
    have r := (A.touch_shift _ _ k).mpr (touches (touching h))
    obtain ⟨j,t⟩ := Fold.available b r
    exact ⟨j,w.matched m i j (touching h) t⟩
  intro j h
  have u : A.touches (M.src j).2 (k + (-k + (M.src j).1)) (shifted d J k Q) := by
    rw [add_neg_cancel_left]
    exact touches (touching h)
  have r := (A.touch_shift _ _ k).mp u
  obtain ⟨i,t⟩ := Fold.available a r
  refine ⟨i,w.matched m i j ?_ ?_⟩
  · rw [wall_iff,t]; exact r
  rw [t]; simp

theorem agree (w : Labels A W L Q) (m : Labels A M L Q)
    (a : A.Covers W Q) (b : A.Covers M Q) :
    Pairs Q 0 0 (localG A W) (localG A M) := by
  have h : shifted d J 0 Q = Q := by simp [shifted,space,clock];exact zero_shift Q
  simpa only [show space d 0 = 0 by simp [space],show clock J 0 = 0 by simp [clock]] using
    w.pairs (k:=0) (by rw [h];exact m) a (M:=M) (by rw [h];exact b)

theorem agree_caps (w : Labels A W L Q) (m : Labels A M L Q)
    (a : A.Covers W Q) (b : A.Covers M Q) :
    (FHG.capsOf actual Q (localG A M)).Perm (FHG.capsOf actual Q (localG A W)) := by
  have t := transport (w.agree m a b).chart
  rw [zero_shift,show move 0 0 = id from funext move_zero,List.map_id] at t
  exact t

#print axioms moved_center
#print axioms Reads.moved
#print axioms Fold.end_shift
#print axioms pairs
#print axioms agree
#print axioms agree_caps
end Labels
end P84T
