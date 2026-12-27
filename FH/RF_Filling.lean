import FH.RF_Local

/-
The recut graph has precisely the prescribed cap actions inside, in order, and exactly the same timed fibers outside.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {x : Site} {t : ℝ} {lam : Record} {L I ℓ : List Ev}

def atom (Q : Box) (v : Node) : List Timed :=
  if v.In Q then v.timed?.toList else []
def showAt (x : Site) (t : ℝ) (l : List Timed) := alx x (fib t l)

theorem show_app (x t l m) : showAt x t (l++m) = showAt x t l ++ showAt x t m := by
  rw [showAt,fib_append,alx_append];rfl
theorem show_nil (x t) : showAt x t [] = [] := rfl
theorem vanishes {v : Node}
    (a : v.site=x → v.time=t → False) : showAt x t (atom Q v) = [] := by
  unfold atom
  split
  · cases v with
    | station => rfl
    | phys s u a₁ a₂ k j =>
      by_cases h : s=x
      · have n : u ≠ t := fun e => a h e
        simp [showAt,Node.timed?,alx,fib,n]
      simp [showAt,Node.timed?,alx,fib,h]
  rfl

theorem nodes_flat (Q : Box) (G : Graph) (A : List (Fin G.N)) :
    nodes Q G A = A.flatMap fun v => atom Q (G.node v) := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    have d : nodes Q G (v::A) = nodes Q G [v] ++ nodes Q G A := by
      unfold nodes
      rw [← List.filterMap_append,← List.filter_append,List.singleton_append]
    rw [d,ih,List.flatMap_cons]
    congr 1
    by_cases a : (G.node v).In Q
    · cases k : G.node v <;> rw [k] at a <;> simp [nodes,k,atom,a,Node.timed?]
    simp [nodes,atom,a]

theorem sink_atom (V : Box) : atom V S.sink = [] := by
  unfold atom
  split <;> rfl

theorem caps_act (h : Valid S) : nodes S.V S.graph = (capsOf S.rk S.V S.G).map toT := by
  rw [nodes_flat,v_list,List.flatMap_cons,List.flatMap_append,S.at0,S.sink_atom,
    List.nil_append,List.flatMap_map,List.flatMap_map]
  have e : ((List.finRange S.G.N).flatMap fun i => atom S.V (S.graph.node (S.old i))) = [] := by
    apply List.flatMap_eq_nil_iff.2
    intro i _
    rw [at_old]
    split
    · exact S.sink_atom _
    next a => exact if_neg a
  rw [e,List.nil_append,capsOf]
  induction List.finRange S.G.E with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons,ih,at_fresh]
    by_cases a : Crossing S.V S.G i
    · rw [if_pos a,atom,if_pos (h.inside i a),List.filter_cons_of_pos (by simpa using a)]
      rfl
    rw [if_neg a,S.sink_atom,List.filter_cons_of_neg (by simpa using a),List.nil_append]

theorem apart (h : Valid S) (n : ¬ inside S.V x t) :
    showAt x t (nodes S.Q S.graph) = showAt x t (nodes S.Q S.G) := by
  have z {v : Node} (a : v.In S.V) : showAt x t (atom S.Q v) = [] := by
    apply vanishes
    intro ex et
    subst x t
    exact n a
  rw [nodes_flat,nodes_flat,v_list,List.flatMap_cons,List.flatMap_append,S.at0,S.sink_atom,
    List.nil_append,List.flatMap_map,List.flatMap_map,show_app]
  have e : showAt x t ((List.finRange S.G.E).flatMap fun i =>
      atom S.Q (S.graph.node (S.fresh i))) = [] := by
    induction List.finRange S.G.E with
    | nil => rfl
    | cons i I ih =>
      rw [List.flatMap_cons,show_app,ih,at_fresh,List.append_nil]
      split
      next a => exact z (h.inside i a)
      rw [S.sink_atom,show_nil]
  rw [e,List.append_nil]
  induction List.finRange S.G.N with
  | nil => rfl
  | cons i I ih =>
    rw [List.flatMap_cons,List.flatMap_cons,show_app,show_app,ih,at_old]
    split
    next a => rw [z a,S.sink_atom,show_nil]
    rfl

#print axioms caps_act
#print axioms apart
end Surgery
end FH.RiskF
end

/-
Shuffle data for one cut. The exterior list carries exactly the same half-actions on the cut and on every probe whose face is not crossed by an interior move.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}

structure Mix (V : Box) (L I ℓ : List Ev) : Prop where
  order : Srt ℓ
  out : L = ℓ.filter fun e => ¬ inP V e.1 e.2
  inn : I = part V ℓ

theorem Mix.free (a : Mix V L I ℓ) : ∀ y ∈ L, ¬ inP V y.1 y.2 := by
  rw [a.out]
  exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
theorem Mix.kept (a : Mix V L I ℓ) : ∀ y ∈ I, inP V y.1 y.2 := by
  rw [a.inn]
  exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
theorem Mix.perm (a : Mix V L I ℓ) : ℓ.Perm (L ++ I) := by
  rw [a.out,a.inn,part]
  have e := (List.filter_append_perm (fun y : Ev => decide (inP V y.1 y.2)) ℓ).symm
  simp only [decide_not]
  exact e.trans (List.perm_append_comm)
theorem Mix.srt (a : Mix V L I ℓ) : Srt I := by
  rw [a.inn]
  exact a.order.filter _
theorem Mix.iAway (a : Mix V L I ℓ) (b : away G ℓ) : away G I := by
  rw [a.inn]
  exact fun y h => b y (List.mem_of_mem_filter h)
theorem distinct (h : Srt ℓ) : (ℓ.map tmE).Pairwise fun a b => a.t ≠ b.t :=
  List.pairwise_map.2 (h.imp fun t => t.ne)

def Blind (V R : Box) := ∀ t e, inP V t e → ¬ Kc R t e

theorem blind_self (V : Box) : Blind V V := by
  intro t e h k
  obtain ⟨_,x,o,a,b,c₁,c₂,r,n⟩ := k.cross
  subst e
  exact n (iff_of_true (h.1 ⟨x,a,c₁⟩ (by simp [FreeEvent.units]))
    (h.1 ⟨nbr x o,b,c₂⟩ (by simp [FreeEvent.units])))

theorem Mix.half (a : Mix V L I ℓ) {R} (b : Blind V R) : hv R ℓ = hv R L := by
  rw [a.out,← hv_filter,← hv_filter R (ℓ.filter fun y => ¬ inP V y.1 y.2),List.filter_filter]
  congr 1
  refine List.filter_congr fun y _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact (and_iff_left_of_imp fun k j => b _ _ j k).symm

theorem Mix.inner (a : Mix V L I ℓ) (h : away G ℓ)
    (sub : V.sites ⊆ Q.sites ∧ Q.t0 ≤ V.t0 ∧ V.t1 ≤ Q.t1)
    (lam : Record) (u v : Word) : ∀ x ∈ V.sites,
    alx x (events (recP V lam L u v) V G I) = mid V x (events lam Q G ℓ) := by
  intro x hx
  have e : I.filter (fun y => inP V y.1 y.2) = I := List.filter_eq_self.2
    fun y h => decide_eq_true (a.kept y h)
  exact marked_site hx sub a.free (T:=I) (fun y hy => Or.inl (a.kept y hy)) u v
    (by rw [← List.map_append];exact a.perm.map _) (by rw [e])
    (distinct a.order) (distinct a.srt) h (a.iAway h)

theorem Mix.empty (a : Mix V L I ℓ) (h : away G ℓ)
    (lam : Record) (u v : Word) : ∀ x, x ∉ V.sites →
    alx x (events (recP V lam L u v) V G I) = [] := by
  intro x hx
  have e : I.filter (fun y => inP V y.1 y.2) = I := List.filter_eq_self.2
    fun y h => decide_eq_true (a.kept y h)
  exact marked_out (T:=I) hx u v (by rw [e]) (a.iAway h)

#print axioms Mix.inner
#print axioms Mix.half
end FH.RiskF
end

/-
The exterior list determines all exterior site fibers. The upper time face may be taken free of prescribed ties, a condition stable under interior replacements.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
open Surgery
structure Clear (V : Box) (lam : Record) (G : Graph) : Prop where
  bare : ∀ a ∈ lam.acts, a.u.x ∈ V.sites → ¬(V.t0 < a.t ∧ a.t ≤ V.t1)
  gone : ∀ i, (G.node i).site ∈ V.sites → (G.node i).time ≠ V.t1

theorem Clear.no_parent (h : Clear V lam G) (L) (u v) :
    recP V lam L u v = ⟨u,v,hv V L⟩ := by
  have k : lam.acts.filter (fun a => inB V a) = [] := by
    exact List.filter_eq_nil_iff.2 fun a ha e => by
      have s : inB V a := of_decide_eq_true e
      exact h.bare a ha s.1 ⟨s.2.1,s.2.2.le⟩
  rw [recP,k,List.nil_append]

theorem Clear.still (h : Clear V lam G) (f : ∀ y ∈ ℓ, y.1 ≠ V.t1) (Q) :
    Still V (events lam Q G ℓ) := by
  intro x hx
  rw [sky,events,alx_chron,fib_append,fib_append,alx_append,alx_append]
  have z : fib V.t1 (ℓ.map tmE) = [] := by
    refine List.filter_eq_nil_iff.2 fun k hk e => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hk
    exact f y hy (of_decide_eq_true e)
  have a : alx x (fib V.t1 lam.timed) = [] := by
    unfold alx
    rw [List.filter_eq_nil_iff.2 fun k hk e => ?_];rfl
    obtain ⟨hk,t⟩ := List.mem_filter.1 hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hk
    obtain ⟨b,hb,r⟩ := of_decide_eq_true e
    rw [List.mem_singleton.1 hb] at r
    have m : a.t = V.t1 := of_decide_eq_true t
    exact h.bare a ha (r.symm ▸ hx) (by rw [m]; exact ⟨ends _,le_rfl⟩)
  have b : alx x (fib V.t1 (nodes Q G)) = [] := by
    unfold alx
    rw [List.filter_eq_nil_iff.2 fun k hk e => ?_];rfl
    obtain ⟨hk,t⟩ := List.mem_filter.1 hk
    obtain ⟨i,_,at',sx⟩ := node_in hk
    obtain ⟨u,hu,e⟩ := of_decide_eq_true e
    exact h.gone i (((sx u hu).symm.trans e).symm ▸ hx) (at'.symm.trans (of_decide_eq_true t))
  rw [z,a,b]
  rfl

theorem Mix.off_moves (a : Mix V L I ℓ) (n : ¬ inside V x t) :
    showAt x t (ℓ.map tmE) = showAt x t (L.map tmE) := by
  have q : showAt x t (I.map tmE) = [] := by
    unfold showAt alx
    rw [List.filter_eq_nil_iff.2 fun k hk e => ?_];rfl
    obtain ⟨hk,z⟩ := List.mem_filter.1 hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hk
    obtain ⟨u,hu,e⟩ := of_decide_eq_true e
    have s := a.kept y hy
    exact n ⟨e ▸ s.1 u hu,(of_decide_eq_true z : y.1=t) ▸ s.2⟩
  rw [showAt,fib_perm (a.perm.map tmE) (distinct a.order),List.map_append,
      fib_append,alx_append]
  exact (congrArg (_ ++ ·) q).trans (List.append_nil _)

theorem Mix.project (a : Mix V L I ℓ) (n : ¬inside V x t) (lam : Record)
    (G : Graph) (Q : Box) :
    sky (events lam Q G ℓ) x t =
      (showAt x t lam.timed ++ showAt x t (nodes Q G)) ++ showAt x t (L.map tmE) := by
  rw [sky,events,alx_chron,← showAt,show_app,show_app,a.off_moves n]

theorem Mix.mirror (a : Mix V L I ℓ) (d : Mix V L J ℓ') (lam : Record) (G : Graph) (Q : Box) :
    Mirror V (events lam Q G ℓ) (events lam Q G ℓ') := by
  intro x t n
  rw [a.project n,d.project n]

theorem Surgery.recut (S : Surgery) (h : S.Valid)
    (a : Mix S.V L I ℓ) (d : Mix S.V L J ℓ') (lam : Record) :
    Mirror S.V (events lam S.Q S.G ℓ) (events lam S.Q S.graph ℓ') := by
  intro x t n
  rw [a.project n,d.project n,S.apart h n]

#print axioms Surgery.recut
#print axioms Clear.still
end FH.RiskF
end

/-
A reference old filling fixes a cut record. Its full version inserts precisely the caps, its half version is the wall of the marked child kernel.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}

structure Template (S : Surgery) (lam : Record) (L : List Ev) where
  partL : List Ev
  whole : List Ev
  mix : Mix S.V L partL whole
  valid : Valid S.Q lam S.G whole
  clear : Clear S.V lam S.G
  void : Still S.V (events lam S.Q S.G whole)

namespace Template
variable (t : Template S lam L)
def start := wordAt lam.wlo (events lam S.Q S.G t.whole) S.V.t0
def stop := wordAt lam.wlo (events lam S.Q S.G t.whole) S.V.t1
def bare : Record := ⟨t.start,t.stop,hv S.V L⟩
def wall : Record := ⟨t.start,t.stop,hv S.V L ++ capsOf S.rk S.V S.G⟩

theorem witness : trialRec S.rk S.Q lam S.G t.whole S.V = t.wall := by
  unfold trialRec
  rw [t.mix.half (blind_self S.V)]
  rfl

theorem recP_bare : recP S.V lam L t.start t.stop = t.bare :=
  t.clear.no_parent _ _ _

theorem simple : plain t.bare := by
  intro a ha
  change a ∈ hv S.V L at ha
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.1 ha
  unfold hv1 at hy
  cases h : y.2 with
  | pin => rw [h] at hy;simp at hy
  | move =>
    rw [h] at hy
    dsimp only at hy
    split_ifs at hy <;> simp at hy <;> rw [hy]

theorem caps : t.wall.caps = capsOf S.rk S.V S.G := by
  have a : (hv S.V L).filter (fun a => a.kind = .cap) = [] :=
    List.filter_eq_nil_iff.2 fun a h => by simp [t.simple a h]
  have b : (capsOf S.rk S.V S.G).filter (fun a => a.kind = .cap) = capsOf S.rk S.V S.G :=
    List.filter_eq_self.2 fun a ha => by
      obtain ⟨e,_,rfl⟩ := FH.W.mem_capsOf ha
      rfl
  rw [Record.caps,wall,List.filter_append,a,b,List.nil_append]

theorem half : t.wall.acts.filter (fun a => a.kind ≠ .cap) = t.bare.acts := by
  have a : (hv S.V L).filter (fun a => a.kind ≠ .cap) = hv S.V L :=
    List.filter_eq_self.2 fun a h => by simp [t.simple a h]
  have b : (capsOf S.rk S.V S.G).filter (fun a => a.kind ≠ .cap) = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by
      obtain ⟨e,_,rfl⟩ := FH.W.mem_capsOf ha
      simp [capOf]
  rw [wall,List.filter_append,a,b,List.append_nil]
  rfl

theorem pres : presG S.V t.wall S.G = presG S.V t.bare S.G := by
  rw [no_caps t.simple,presG,t.half]
  rfl

theorem action (h : S.Valid) (J : List Ev) :
    events t.wall S.V Graph.empty J = events t.bare S.V S.graph J := by
  have z : nodes S.V Graph.empty = [] := rfl
  rw [events,events,z,List.append_nil,S.caps_act h]
  have e : t.wall.timed = t.bare.timed ++ (capsOf S.rk S.V S.G).map toT := by
    rw [Record.timed,wall,List.map_append];rfl
  rw [e]

theorem ref_driven : Driven S.Q (events lam S.Q S.G t.whole) lam.wlo lam.whi := t.valid.2

theorem same_rec (h : S.Valid) (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ) :
    trialRec S.rk S.Q lam S.G ℓ S.V = t.wall := by
  have r := a.mirror t.mix lam S.G S.Q
  rw [trialRec,a.half (blind_self S.V),
    r.lo (chron_so _) (chron_so _) z.2 t.ref_driven h.sub.1,
    r.hi (chron_so _) (chron_so _) z.2 t.ref_driven h.sub.1]
  rfl

#print axioms same_rec
#print axioms action
#print axioms pres
end Template
end FH.RiskF
end

/-
Cut old valid fillings and rejoin every valid unmarked replacement. The latter preserves all exterior site chains and hence the parent wall.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}

namespace Template
variable (t : Template S lam L)

structure Seen (m n : List Timed) : Prop where
  drive : Driven S.Q m lam.wlo lam.whi
  ext : Mirror S.V m (events lam S.Q S.G t.whole)
  mid : ∀ x ∈ S.V.sites, alx x n = FH.RiskF.mid S.V x m
  off : ∀ x, x ∉ S.V.sites → alx x n = []

theorem forward (h : S.Valid) (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ)
    (d : away S.G ℓ) :
    Valid S.V t.bare S.G I ∧
    t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I) := by
  have r := a.mirror t.mix lam S.G S.Q
  have s := r.symm.still t.void
  have p := a.inner d h.sub lam t.start t.stop
  have e := a.empty d lam t.start t.stop
  rw [t.recP_bare] at p e
  have dr : Driven S.Q (events lam S.Q S.G ℓ) lam.wlo lam.whi := z.2
  let Y : Word := fun x => if x ∈ S.V.sites then t.stop x else t.start x
  refine ⟨⟨?_,Y,(run_ch _ _ _).2 fun x => ?_,fun _ hx => if_pos hx⟩,dr,r,p,e⟩
  · intro y hy
    exact ok_in (a.kept _ hy) (z.1 y ((a.perm.mem_iff).2 (List.mem_append_right _ hy)))
  by_cases hx : x ∈ S.V.sites
  · change ch _ (t.start x) = _
    rw [p x hx,show Y x = t.stop x from if_pos hx,start,stop,
      ← r.lo (chron_so _) (chron_so _) dr t.ref_driven h.sub.1,
      ← r.hi (chron_so _) (chron_so _) dr t.ref_driven h.sub.1]
    exact dr.mid (chron_so _) s hx
  rw [e x hx,show Y x = t.start x from if_neg hx]
  rfl

theorem backward (h : S.Valid) (a : Mix S.V L I ℓ) (z : Valid S.V t.wall Graph.empty I)
    (d : away S.graph ℓ) :
    Valid S.Q lam S.graph ℓ ∧
    t.Seen (events lam S.Q S.graph ℓ) (events t.wall S.V Graph.empty I) := by
  have r := S.recut h t.mix a lam
  have p := a.inner d h.sub lam t.start t.stop
  have e := a.empty d lam t.start t.stop
  rw [t.recP_bare,← t.action h] at p e
  have dr := r.join (chron_so _) (chron_so _) t.ref_driven t.void (by
    intro x hx
    rw [← p x hx]
    obtain ⟨y,k,v⟩ := z.2
    exact ((run_ch _ _ _).1 k x).trans (congrArg some (v _ hx)))
  refine ⟨⟨?_,dr⟩,dr,r.symm,p,e⟩
  intro y hy
  rcases List.mem_append.1 (a.perm.mem_iff.1 hy) with b|b
  · exact t.valid.1 _ (t.mix.perm.mem_iff.2 (List.mem_append_left _ b))
  have m := z.1 _ b
  cases g : y.2 with
  | pin x i j =>
    rw [g] at m
    exact ⟨h.sub.1 m.1,m.2⟩
  | move x o i j k n =>
    rw [g] at m
    exact ⟨h.sub.1 m.1,h.sub.1 m.2.1,m.2.2⟩

#print axioms forward
#print axioms backward
end Template
end FH.RiskF
end

/-
After closing both directions of the path correspondence, subtract the active filling. Its exterior occupation is common and the potential differs from a common reference only by the surface charge.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
namespace Template
variable {t : Template S lam L}

theorem Seen.lo (p : t.Seen m n) (h : S.Valid) (d : So' Timed.t m) :
    wordAt lam.wlo m S.V.t0 = t.start :=
  p.ext.lo d (chron_so _) p.drive t.ref_driven h.sub.1

theorem Seen.current (p : t.Seen m n) (h : S.Valid)
    (d : So' Timed.t m) (e : So' Timed.t n) :
    ∀ x ∈ S.V.sites, ∀ y, S.V.t0 < y → y < S.V.t1 →
      wordAt t.start n y x = wordAt lam.wlo m y x := by
  obtain ⟨_,r,_⟩ := p.drive
  intro x hx y a b
  exact piece_word d e r (ends S.V) (u:=t.start) (fun i _ => congrFun (p.lo h d).symm i)
    p.mid p.off hx a.le b

def auxO (t : Template S lam L) := remainderO S.Q S.V lam.wlo (events lam S.Q S.G t.whole)
def auxP (t : Template S lam L) (Φ : MPot) :=
  S.reference Φ ⟨lam.wlo,events lam S.Q S.G t.whole⟩

theorem Seen.occ (p : t.Seen m n) (h : S.Valid)
    (d : So' Timed.t m) (e : So' Timed.t n) :
    occupation S.Q lam.wlo m = t.auxO + occupation S.V t.start n := by
  rw [same_occ (p.current h d e),auxO,← p.ext.occ d (chron_so _) p.drive t.ref_driven h.sub]
  exact (sub_add_cancel _ _).symm

theorem Seen.visible (p : t.Seen m n) (h : S.Valid)
    (d : So' Timed.t m) (e : So' Timed.t n) :
    (∀ X, Str S.V X → AgreeOn X ⟨lam.wlo,m⟩ ⟨t.start,n⟩) ∧
    ∀ X, Surgery.outer S.Q S.V X →
      AgreeOn X ⟨lam.wlo,m⟩ ⟨lam.wlo,events lam S.Q S.G t.whole⟩ := by
  obtain ⟨_,r,_⟩ := p.drive
  exact ⟨fun _ hx => piece_agree d e r (ends S.V) (fun i _ => congrFun (p.lo h d).symm i)
    p.mid p.off hx,fun _ hx => p.ext.agree d (chron_so _) p.drive t.ref_driven h.sub.1 hx⟩

theorem Seen.before {c : Case} (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I))
    (h : S.Valid) (g : FH.U.PotOkM c.P.ε₀ c.Φ) :
    |pot c.Φ .open_ S.Q lam S.G ℓ - pot c.Φ .open_ S.V t.bare S.G I - t.auxP c.Φ| ≤
      3 * S.charges := by
  obtain ⟨x,y⟩ := p.visible h (chron_so _) (chron_so _)
  exact S.local_fee h g (M:=S.G.marks) (N:=S.G.marks)
    ⟨x,y,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Seen.after {c : Case} (p : t.Seen (events lam S.Q S.graph ℓ)
    (events t.wall S.V Graph.empty I))
    (h : S.Valid) (g : FH.U.PotOkM c.P.ε₀ c.Φ) :
    |pot c.Φ .open_ S.Q lam S.graph ℓ - pot c.Φ .open_ S.V t.wall Graph.empty I - t.auxP c.Φ| ≤
      3 * S.charges := by
  obtain ⟨x,y⟩ := p.visible h (chron_so _) (chron_so _)
  exact S.local_fee h g (M:=S.graph.marks) (N:=[])
    ⟨x,y,fun _ r a => S.free_inner h r a,fun _ r => S.free_outer h r⟩

#print axioms Seen.occ
#print axioms Seen.before
#print axioms Seen.after
end Template
end FH.RiskF
end

/-
Protected trials receive the original end words, exact half-actions and cap list. This includes touches in time and randomized flag laws.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {F : Flag} {R : Box}

structure Watch (V R : Box) : Prop where
  protect : Protected V R
  blind : Blind V R
  start : ∀ x ∈ R.sites, ¬ inside V x R.t0
  stop : ∀ x ∈ R.sites, ¬ inside V x R.t1

def Trial (F : Flag) (R : Box) :=
  ∃ ph u v, u ∈ Set.Icc F.r (2*F.r) ∧ v ∈ cubeS (1/8) u ∧ R = cand ph F.x u v
def Exterior (V : Box) (F : Flag) := 0 ≤ F.r ∧ ∀ R, Trial F R → Watch V R
def Interior (V : Box) (F : Flag) := 0 ≤ F.r ∧ ∀ R, Trial F R → Nest V R

theorem chance_same (q : 0 ≤ F.r) {U W : Box} {rec rec' : Record} {G G' : Graph}
    {ℓ ℓ' : List Ev} (k : ∀ R, Trial F R →
      (Admitted P A R (trialRec rk U rec G ℓ R) ↔ Admitted P A R (trialRec rk W rec' G' ℓ' R))) :
    chance rk P A F U rec G ℓ = chance rk P A F W rec' G' ℓ' := by
  have eq : ∀ f g : Box → ℝ≥0∞, (∀ R, Trial F R → f R = g R) → F.avg f = F.avg g := by
    intro f g h
    have he (ph) (w) (hw : w ∈ Set.Icc F.r (2*F.r)) :
        placeE (1/8) w (fun v => f (cand ph F.x w v)) =
        placeE (1/8) w (fun v => g (cand ph F.x w v)) := by
      unfold placeE
      exact congrArg (_ * ·) (setLIntegral_congr_fun
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
        fun _ hv => h _ ⟨ph,w,_,hw,hv,rfl⟩)
    unfold Flag.avg
    refine tsum_congr fun ph => ?_
    split_ifs
    · exact congrArg (_ * ·) (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Icc (he ph)))
    rw [he ph _ ⟨le_rfl,by linarith⟩]
  have b := eq (fun R => if Admitted P A R (trialRec rk U rec G ℓ R) then 1 else 0)
    (fun R => if Admitted P A R (trialRec rk W rec' G' ℓ' R) then 1 else 0)
    (fun R h => by dsimp only;rw [k R h])
  unfold chance
  rw [b]

theorem compare_trial (s : Watch V R) (b : V.sites ⊆ Q.sites) (a : Mix V L I ℓ)
    (a' : Mix V L J ℓ') (r : Mirror V (events lam Q G ℓ) (events lam Q H ℓ'))
    (g : Valid Q lam G ℓ) (j : Valid Q lam H ℓ') (p : capsOf rk R G = capsOf rk R H) :
    Admitted P A R (trialRec rk Q lam G ℓ R) ↔ Admitted P A R (trialRec rk Q lam H ℓ' R) := by
  have e := r.word (chron_so _) (chron_so _) g.2 j.2 b
  rw [trialRec,trialRec,a.half s.blind,a'.half s.blind,p]
  exact admit_iff _ _ (fun _ h => e _ _ (s.start _ h)) (fun _ h => e _ _ (s.stop _ h)) _

namespace Template
variable {t : Template S lam L}
theorem inner_trial (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I))
    (h : S.Valid) (a : Mix S.V L I ℓ) (b : Nest S.V R) :
    Admitted P A R (trialRec S.rk S.Q lam S.G ℓ R) ↔
    Admitted P A R (trialRec S.rk S.V t.bare S.G I R) := by
  have eq := p.current h (chron_so _) (chron_so _)
  unfold trialRec
  rw [show hv R I = hv R ℓ by rw [a.inn,b.half]]
  exact admit_iff _ _
    (fun _ m => (eq _ (b.hold m).1 _ b.t0 ((ends R).trans b.t1)).symm)
    (fun _ m => (eq _ (b.hold m).1 _ (b.t0.trans (ends R)) b.t1).symm) _

theorem inner_flag (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I))
    (h : S.Valid) (a : Mix S.V L I ℓ) (b : Interior S.V F) (P A) :
    chance S.rk P A F S.Q lam S.G ℓ = chance S.rk P A F S.V t.bare S.G I :=
  chance_same b.1 (fun R f => inner_trial p h a (b.2 R f))

theorem outer_after (t : Template S lam L) (h : S.Valid) (r : LocalRK S.rk)
    (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.graph ℓ) (b : Watch S.V R) :
    Admitted P A R (trialRec S.rk S.Q lam S.graph ℓ R) ↔
    Admitted P A R (trialRec S.rk S.Q lam S.G t.whole R) :=
  compare_trial b h.sub.1 a t.mix (S.recut h t.mix a lam).symm z t.valid (S.caps h b.protect r)

theorem outer_before (t : Template S lam L) (h : S.Valid)
    (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ) (b : Watch S.V R) :
    Admitted P A R (trialRec S.rk S.Q lam S.G ℓ R) ↔
    Admitted P A R (trialRec S.rk S.Q lam S.G t.whole R) :=
  compare_trial b h.sub.1 a t.mix (a.mirror t.mix lam _ _) z t.valid rfl

#print axioms outer_after
#print axioms inner_flag
end Template
end FH.RiskF
end
