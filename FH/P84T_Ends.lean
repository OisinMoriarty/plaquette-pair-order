import FH.P84T_Rank
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.RiskH.Translate Classical
variable {a : Site} {j : ℤ} {G L : FHG.Graph} {Q : Box}

/-- A cap retains its original base relative to the current chart. -/
def slide (a : Site) (j : ℤ) : FHG.Node → FHG.Node
  | .station x t => .station (x+a) (t+j)
  | .phys x t u v s b => .phys (x+a) (t+j) u v s (b.map (· + j))

def bslide (a : Site) (j : ℤ) : B.Node → B.Node
  | .station x t => .station (x+a) (t+j)
  | .phys x t u v s b => .phys (x+a) (t+j) u v s (b.map (· + j))

theorem slide_proj (x : FHG.Node) :
    W.nB (T.tN (slide a j x)) = bslide a j (W.nB (T.tN x)) := by cases x <;> rfl

theorem site_b (x : B.Node) : (bslide a j x).site = x.site + a := by cases x <;> rfl
theorem time_b (x : B.Node) : (bslide a j x).time = x.time + j := by
  cases x <;> simp [B.Node.time,bslide]

theorem inside_b (x : B.Node) : (bslide a j x).In (shift a j Q) ↔ x.In Q := by
  rw [B.Node.In,site_b,time_b,site,t1]
  simp [B.Node.In,shift]

theorem base_b (x : B.Node) : B.baseOf (shift a j Q) (bslide a j x) = B.baseOf Q x + j := by
  have i (t : ℤ) : B.inT (shift a j Q) ((t+j:ℤ):ℝ) ↔ B.inT Q t := by
    rw [B.inT,t1,Int.cast_add]; simp [shift,B.inT]
  cases x with
  | station => rfl
  | phys x u v w s b =>
    cases b with
    | some => rfl
    | none =>
      simp only [B.baseOf,bslide,Option.map_none,Int.floor_add_intCast,Int.ceil_add_intCast,i,
        show (shift a j Q).ph.rev = Q.ph.rev from rfl]
      split_ifs <;> rfl

theorem face_b (x : B.Node) : B.faceOut (shift a j Q) (bslide a j x) = B.faceOut Q x := by
  simp only [B.faceOut,B.Beyond,site_b,time_b,shift,Prod.fst_add,Prod.snd_add,
    add_lt_add_iff_right,add_le_add_iff_right,add_right_comm Q.x1 a.1 (Q.L1:ℤ),
    add_right_comm Q.x2 a.2 (Q.L2:ℤ)]

def tip (G : FHG.Graph) (e : Fin G.E) (b : Bool) :=
  G.node (if b then (G.edge e).hd else (G.edge e).tl)

structure Match (a : Site) (j : ℤ) (G L : FHG.Graph) (e : Fin G.E) (f : Fin L.E) : Prop where
  id : e.val = f.val
  ends : ∀ b, tip L f b = slide a j (tip G e b)
  ne : (L.edge f).ne = (G.edge e).ne
  pe : (L.edge f).pe = (G.edge e).pe

theorem end_proj (G : FHG.Graph) (e : Fin G.E) (b : Bool) :
    (project G).node ((project G).end_ e b) = W.nB (T.tN (tip G e b)) := by
  cases b
  · exact W.node_tl (T.tG G) e
  · exact W.node_hd (T.tG G) e

theorem iscross (Q : Box) (G : FHG.Graph) (e : Fin G.E) :
    (e:ℕ) ∈ (project G).crossing Q ↔ FHG.Crossing Q G e := by
  rw [← T.cross_eq]
  exact W.cross_iff Q (T.tG G) e

variable {e : Fin G.E} {f : Fin L.E}
namespace Match
variable (h : Match a j G L e f)
include h
theorem proj (b : Bool) :
    (project L).node ((project L).end_ e b) =
      bslide a j ((project G).node ((project G).end_ e b)) := by
  rw [end_proj G,h.id,end_proj L,h.ends,slide_proj]

theorem inner (Q : Box) (b : Bool) :
    (project L).Inner (shift a j Q) e b ↔ (project G).Inner Q e b := by
  simp only [B.Graph.Inner,h.proj,inside_b]

theorem crosses (Q : Box) : FHG.Crossing (shift a j Q) L f ↔ FHG.Crossing Q G e := by
  rw [← iscross,← iscross,← h.id]
  have g : (e:ℕ) ∈ (project G).E := Finset.mem_range.mpr e.isLt
  have l : (e:ℕ) ∈ (project L).E := Finset.mem_range.mpr (h.id.trans_lt f.isLt)
  simp only [B.Graph.crossing,Finset.mem_filter,g,l,true_and,B.Graph.Crossing,h.inner]

theorem orientation (Q : Box) :
    (project L).innerB (shift a j Q) e = (project G).innerB Q e := by
  simp only [B.Graph.innerB,h.inner]
end Match

structure Pairs (Q : Box) (a : Site) (j : ℤ) (G L : FHG.Graph) : Prop where
  forward : ∀ e, FHG.Crossing Q G e → ∃ f, Match a j G L e f
  backward : ∀ f, FHG.Crossing (shift a j Q) L f → ∃ e, Match a j G L e f

namespace Pairs
variable (h : Pairs Q a j G L)
include h

theorem present {i : ℕ} (hi : i ∈ (project G).crossing Q) :
    ∃ (e : Fin G.E) (f : Fin L.E), i = e.val ∧ Match a j G L e f := by
  have t : i < G.E := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  obtain ⟨f,u⟩ := h.forward ⟨i,t⟩ ((iscross ..).mp hi)
  exact ⟨⟨i,t⟩,f,rfl,u⟩

theorem crossing : (project L).crossing (shift a j Q) = (project G).crossing Q := by
  ext i
  constructor
  · intro hi
    have t : i < L.E := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    let f : Fin L.E := ⟨i,t⟩
    have c := (iscross _ L f).mp hi
    obtain ⟨e,u⟩ := h.backward f c
    change f.val ∈ (project G).crossing Q
    rw [← u.id]
    exact (iscross _ _ e).mpr ((u.crosses Q).mp c)
  intro hi
  obtain ⟨e,f,rfl,u⟩ := h.present hi
  rw [u.id]
  exact (iscross _ _ f).mpr ((u.crosses Q).mpr ((iscross ..).mp hi))

theorem chart : Chart Q a j (project G) (project L) := by
  refine ⟨h.crossing,?_,?_,?_,?_,?_⟩
  all_goals
    intro i hi
    obtain ⟨e,f,rfl,u⟩ := h.present hi
  · rw [B.Graph.face,B.Graph.outer,u.orientation,u.proj,face_b]; rfl
  · have ne : (project L).ne e = (project G).ne e := by
      have p (D : FHG.Graph) (i : Fin D.E) : (project D).ne i = (D.edge i).ne := by
        simp [project,W.toB,T.tG,T.tE]
      rw [p G,u.id,p L,u.ne]
    rw [B.Graph.sne,u.orientation,ne]; rfl
  · rw [B.Graph.inner,u.orientation,u.proj,site_b]; rfl
  · rw [B.Graph.inner,u.orientation,u.proj,base_b]; rfl
  · have p (D : FHG.Graph) (i : Fin D.E) : (project D).pe i = (D.edge i).pe := by
      simp [project,W.toB,T.tG,T.tE]
    rw [p G,u.id,p L,u.pe]

theorem record {w w' v v' : Word} {A B : List Action}
    (lo : same Q a w w') (hi : same Q a v v') (act : B.Perm (A.map (move a j))) :
    Related Q a j ⟨w,v,A ++ FHG.capsOf actual Q G⟩
      ⟨w',v',B ++ FHG.capsOf actual (shift a j Q) L⟩ := by
  refine ⟨lo,hi,?_⟩
  simp only [List.map_append]
  exact act.append (transport h.chart)

end Pairs
#print axioms base_b
#print axioms face_b
#print axioms Match.crosses
#print axioms Pairs.chart
#print axioms Pairs.record
end P84T
