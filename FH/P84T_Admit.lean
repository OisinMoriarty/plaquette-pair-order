import FH.P84T_Clear
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical Cut
open FH.P84R (recordAt fresh Dom paid)
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}

theorem half_kind (Q : Box) (fl : FreeList) : ∀ a ∈ FHG.halves Q fl, a.kind = .half := by
  intro a h
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  cases f : fl.2.2 i <;> rw [f] at h
  · repeat
      first | split at h | simp only [List.mem_singleton,List.not_mem_nil] at h | subst a | rfl | contradiction
  · contradiction

theorem record_caps (h : FHG.THist) (G : FHG.Graph) (Q : Box) :
    (recordAt h actual G Q).caps = FHG.capsOf actual Q G := by
  have a : (FHG.halves Q h.liftFl).filter (fun a => a.kind = .cap) = [] :=
    List.filter_eq_nil_iff.mpr fun u m => by simp [half_kind _ _ u m]
  have b : (FHG.capsOf actual Q G).filter (fun a => a.kind = .cap) =
      FHG.capsOf actual Q G :=
    List.filter_eq_self.mpr fun _ t => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
      rfl
  simp only [Record.caps,recordAt,List.filter_append,a,b,List.nil_append]

def floorCharge (G : FHG.Graph) : ℝ :=
  (Set.finite_range (fun e => (G.edge e).charge)).bddBelow.choose

theorem floor_le (e : Fin G.E) : floorCharge G ≤ (G.edge e).charge :=
  (Set.finite_range (fun e => (G.edge e).charge)).bddBelow.choose_spec ⟨e,rfl⟩

namespace Arena
variable {c : Arena} {e : Option FHG.Flag} {x : V3} {u : ℝ} {B : ℝ≥0∞}

structure Opened (c : Arena) (x : V3) (u : ℝ) (Q : Box) : Prop where
  fit : RiskF.Fit x u Q
  center : Dom c.d c.J x
  width : 8*u ≤ c.d
  period : c.d ≤ c.J
  lo : Q.t0 ∉ faces c.J c.G
  hi : Q.t1 ∉ faces c.J c.G
  valid : P84T.Exit c.A (c.window x u) Q (floorCharge c.G)

theorem window_spec (c : Arena) (x : V3) (t : 1024 ≤ u) (a : 8*u ≤ c.d) (b : c.d ≤ c.J) :
    Wide c.A (c.window x u) ∧ Tracks c.A (c.window x u) c.L (Q3 x (8+2*u)) :=
  view_spec (u:=8+2*u) c.A c.L x (by linarith) b

theorem Opened.local_cut (p : Opened c x u Q) :
    P84A.LocalCut c.d c.J Q actual c.G (c.localGraph x u)
      p.valid.toCut.after.graph (outside c.d c.J Q c.G) :=
  p.valid.shared (place p.center p.fit (by linarith [p.width,p.fit.low]) p.period) p.hi

theorem Opened.wide (p : Opened c x u Q) : Wide c.A (c.window x u) :=
  (c.window_spec x p.fit.low p.width p.period).1

theorem Opened.labels (p : Opened c x u Q) {R : Box} (l : R.set ⊆ Q3 x (2*u)) :
    Labels c.A (c.window x u) c.L R :=
  (c.window_spec x p.fit.low p.width p.period).2.box l le_rfl

theorem opened_exit [FHGR.U.Item3] (m : Dom c.d c.J x) (t : 1024 ≤ u) (a : 8*u ≤ c.d)
    (b : c.d ≤ c.J) (z : ∀ Q, Opened c x u Q → c.single e x u Q ≤ paid u * B) :
    c.Exit e x u B := by
  refine exit_of_fixed (faces c.J c.G) faces_countable t ?_
  rintro Q f lo hi ⟨h,v⟩
  have cut := (c.window_spec x t a b).1.cut m f (by linarith) b
  have d : 0 < c.d := by exact_mod_cast (show (0:ℝ) < c.d by linarith)
  exact z Q ⟨f,m,a,b,lo,hi,exit_of cut d (d.trans_le b) floor_le v
    (List.Perm.of_eq (record_caps h _ Q))⟩

#print axioms half_kind
#print axioms record_caps
#print axioms floor_le
#print axioms window_spec
#print axioms Opened.local_cut
#print axioms Opened.wide
#print axioms Opened.labels
#print axioms opened_exit
end Arena
end P84T
