import FH.P84T_Names
noncomputable section
namespace P84T
open FH Classical Cut
open P84R (Dom move_box move_add move_zero shifted_box)
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q R : Box} {A : Fold d J G} {W : Window G}
  {s : Set V3} {x y : V3} {u v r₀ rm : ℝ} {F : FHG.Flag} {Fl : List FHG.Flag} {L : Names G}

theorem point_image (n : FHG.Node) (c : Copy) :
    FHG.pt (image d J c n) = P84R.move d J c (FHG.pt n) := by
  simp [P84R.move,FHG.pt,image_site,image_time,space,clock]

def zones (Fl : List FHG.Flag) : Set V3 :=
  {x | ∃ F ∈ Fl, x ∈ Q3 F.x (16*F.r)}

theorem apart_orbit (a : ∀ c, Disjoint (FHG.Q3 x u) (FHG.shV d J c (FHG.Q3 y v)))
    (p : V3) (c k : Copy) (i : P84R.move d J c p ∈ Q3 x u)
    (j : P84R.move d J k p ∈ Q3 y v) : False := by
  have z := a (c-k)
  rw [shifted_box] at z
  have l := (move_box d J (c-k)).mpr j
  rw [move_add,sub_add_cancel] at l
  exact Set.disjoint_left.mp z i l

theorem zones_sparse (h : FHG.FlagsOkT r₀ rm d J Fl) : Sparse d J (zones Fl) := by
  rintro n c k ⟨F,hF,i⟩ ⟨E,hE,j⟩
  rw [point_image] at i j
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hF
  obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hE
  rcases lt_trichotomy l m with t|t|t
  · exact False.elim (apart_orbit ((List.pairwise_iff_get.mp h.disj) l m t) _ _ _ i j)
  · subst m
    by_contra ne
    have z := h.emb _ (List.get_mem Fl l) (c-k) (sub_ne_zero.mpr ne)
    rw [shifted_box] at z
    have q := (move_box d J (c-k)).mpr j
    rw [move_add,sub_add_cancel] at q
    exact Set.disjoint_left.mp z i q
  exact False.elim (apart_orbit ((List.pairwise_iff_get.mp h.disj) m l t) _ _ _ j i)

theorem Reads.close (a : Reads F Q) (r : 1024 ≤ F.r) : Q.set ⊆ Q3 F.x (2*F.r) := by
  obtain ⟨ph,w,b,h,t,rfl⟩ := a
  exact (RiskF.fits ph F.x (r.trans h.1) t).close.trans (RiskF.spot_mono h.2)

theorem Reads.inner (a : Reads F Q) (r : 1024 ≤ F.r) (m : Dom d J F.x)
    (l : 8*F.r ≤ d) (n : d ≤ J) : Inner d J Q := by
  obtain ⟨ph,w,b,h,t,rfl⟩ := a
  exact P84T.inner (place m (RiskF.fits ph F.x (r.trans h.1) t) (by linarith [h.2]) n)

theorem Tracks.zones_read (z : Tracks A W L (zones Fl)) (p : F ∈ Fl)
    (a : Reads F Q) (r : 1024 ≤ F.r) : Labels A W L Q :=
  z.labels fun _ u _ b => ⟨F,p,RiskF.spot_add b (a.close r u) (by linarith)⟩

theorem Tracks.read (z : Tracks A W L (Q3 F.x u))
    (a : Reads F Q) (r : 1024 ≤ F.r) (l : 8 + 2*F.r ≤ u) : Labels A W L Q :=
  z.box (a.close r) l

theorem initial_names (g : FHGR.U.GraphOkT d J G) (h : FHG.FlagsOkT r₀ rm d J Fl)
    (r : 1024 ≤ r₀) :
    ∃ L : Names (FHG.anchorG G), ∀ F ∈ Fl, ∀ Q, Reads F Q →
      Labels (initial (FHG.Anchor.ok g)) (shell (FHG.anchorG G)) L Q := by
  obtain ⟨L,k⟩ := assign_names (zones_sparse h) (initial (FHG.Anchor.ok g)) (shell (FHG.anchorG G))
  exact ⟨L,fun _ p _ a => k.zones_read p a (r.trans (h.scale _ p).1)⟩

#print axioms apart_orbit
#print axioms zones_sparse
#print axioms Reads.close
#print axioms Reads.inner
#print axioms Tracks.zones_read
#print axioms Tracks.read
#print axioms initial_names
end P84T
