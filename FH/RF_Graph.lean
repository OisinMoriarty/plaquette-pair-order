import FH.RF_Division
import FH.W_WF
import FH.W_Rank
import FH.U_B8
import FH.SH_MDisplacement

/-
Replacing the interior of a box. Old edge indices survive. Unused indices are assigned to isolated loops outside the ambient box.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

structure Surgery where
  Q : Box
  V : Box
  G : Graph
  rk : RankRule
  minC : ℝ

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

abbrev N := (S.G.N+S.G.E)+1
abbrev E := S.G.E + S.N
abbrev old (v : Fin S.G.N) : Fin S.N := (Fin.castAdd S.G.E v).succ
abbrev fresh (e : Fin S.G.E) : Fin S.N := (Fin.natAdd S.G.N e).succ
abbrev idx (e : Fin S.G.E) : Fin S.E := Fin.castAdd S.N e
abbrev ext (v : Fin S.N) : Fin S.E := Fin.natAdd S.G.E v

def north : Site := (S.Q.x1-1,S.Q.x2)
def sink := Node.station S.north 0
theorem sink_out : S.sink.site ∉ S.Q.sites := by
  simp [sink,Node.site,north,Box.sites]
theorem sink_off : ¬ S.sink.In S.Q := fun h => S.sink_out h.1

def iv (e : Fin S.G.E) : Fin S.G.N :=
  if (S.G.node (S.G.edge e).hd).In S.V then (S.G.edge e).hd else (S.G.edge e).tl
def inc (e : Fin S.G.E) : Node :=
  let a := capOf S.rk S.V S.G e
  .phys a.u.x a.t a.u.a a.u.a' 0 (some (baseOf S.V (S.G.node (S.iv e))))

def node : Fin S.N → Node :=
  Fin.cases S.sink (Fin.append
    (fun v => if (S.G.node v).In S.V then S.sink else S.G.node v)
    (fun e => if Crossing S.V S.G e then S.inc e else S.sink))

def endpoint (e : Fin S.G.E) (v : Fin S.G.N) :=
  if (S.G.node v).In S.V then S.fresh e else S.old v
def pad (v : Fin S.N) : GEdge S.N :=
  ⟨v,v,0,0,(S.north,0),(S.north,0),false,S.minC⟩
def adj (e : Fin S.G.E) : GEdge S.N :=
  if Full S.V S.G e then S.pad 0 else
    let a := S.G.edge e
    ⟨S.endpoint e a.tl,S.endpoint e a.hd,a.ne,a.pe,a.tl₀,a.hd₀,a.locHd,a.charge⟩
def spare (v : Fin S.N) := if S.node v = S.sink then v else 0
def graph : Graph := ⟨S.N,S.node,S.E,Fin.append S.adj (fun v => S.pad (S.spare v))⟩

@[simp] theorem at0 : S.graph.node (0 : Fin S.N) = S.sink := rfl
@[simp] theorem at_old (v) : S.graph.node (S.old v) =
    if (S.G.node v).In S.V then S.sink else S.G.node v := by
  simp [graph,node,old]
@[simp] theorem at_fresh (e) : S.graph.node (S.fresh e) =
    if Crossing S.V S.G e then S.inc e else S.sink := by
  simp [graph,node,fresh]
@[simp] theorem at_idx (e) : S.graph.edge (S.idx e) = S.adj e := by simp [graph,idx]
@[simp] theorem at_ext (v) : S.graph.edge (S.ext v) = S.pad (S.spare v) := by simp [graph,ext]
@[simp] theorem spare_at (v) : S.graph.node (S.spare v) = S.sink := by
  change S.node (S.spare v) = _
  unfold spare
  split
  · assumption
  · rfl
@[simp] theorem ne_of (v e) : S.old v ≠ S.fresh e := by
  intro he
  have h := congrArg Fin.val he
  change v.val + 1 = S.G.N + e.val + 1 at h
  omega
@[simp] theorem ne_fo (e v) : S.fresh e ≠ S.old v := (S.ne_of v e).symm
@[simp] theorem old_inj {v w} : S.old v = S.old w ↔ v=w := by simp [old]
@[simp] theorem fresh_inj {e j} : S.fresh e = S.fresh j ↔ e=j := by simp [fresh]
@[simp] theorem old_ne (v) : S.old v ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem fresh_ne (e) : S.fresh e ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem ne_old (v) : 0 ≠ S.old v := (S.old_ne v).symm
@[simp] theorem ne_fresh (e) : 0 ≠ S.fresh e := (S.fresh_ne e).symm

theorem vertices (v : Fin S.N) :
    v=0 ∨ (∃ i,v=S.old i) ∨ ∃ e,v=S.fresh e := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) v
  refine Fin.addCases (m:=S.G.N) (n:=S.G.E) (fun i => Or.inr (Or.inl ⟨i,rfl⟩))
    (fun e => Or.inr (Or.inr ⟨e,rfl⟩)) j
theorem edges (e : Fin S.E) :
    (∃ i,e=S.idx i) ∨ ∃ v,e=S.ext v :=
  Fin.addCases (m:=S.G.E) (n:=S.N)
    (motive:=fun e => (∃ i,e=S.idx i) ∨ ∃ v,e=S.ext v)
    (fun i => Or.inl ⟨i,rfl⟩) (fun v => Or.inr ⟨v,rfl⟩) e

#print axioms vertices
#print axioms edges
end Surgery
end FH.RiskF
end

/-
An admitted record supplies valid cap times, levels and bounded depth. The reattached end remembers a floor or ceiling of the original end.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
structure Valid : Prop where
  host : FH.U.GraphOk S.Q S.G
  sub : S.V.sites ⊆ S.Q.sites ∧ S.Q.t0 ≤ S.V.t0 ∧ S.V.t1 ≤ S.Q.t1
  charge : ∀ e, S.minC ≤ (S.G.edge e).charge
  inside : ∀ e, Crossing S.V S.G e → (S.inc e).In S.V
  near : ∀ e, Crossing S.V S.G e →
    |(S.inc e).time - (baseOf S.V (S.G.node (S.iv e)) : ℝ)| ≤ η / 2
  depth : ∀ e, Crossing S.V S.G e →
    faceDepth S.V (capOf S.rk S.V S.G e).f (S.inc e).site (S.inc e).time ≤ 8
  sep : ∀ e i, Crossing S.V S.G e → Crossing S.V S.G i →
    (S.inc e).time = (S.inc i).time → e = i

theorem time_eq (e) : (S.inc e).time =
    capTime S.V (baseOf S.V (S.G.node (S.iv e))) (S.rk S.V S.G e) := by
  unfold inc iv capOf
  simp only [Node.time]
  split <;> rfl
theorem site_eq (e) : (S.inc e).site = (S.G.node (S.iv e)).site := by
  unfold inc iv capOf
  by_cases h : (S.G.node (S.G.edge e).hd).In S.V <;> simp only [h, if_true,if_false] <;> rfl

theorem time_inj {m n : ℕ} (hm : m ≤ Ms V.s) (hn : n ≤ Ms V.s)
    {i j : ℤ} (h : capTime V i m = capTime V j n) : m=n := by
  have a := abs_le.1 (FH.W.capTime_near V i hm)
  have b := abs_le.1 (FH.W.capTime_near V j hn)
  have z : |(i:ℝ) - j| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [FH.W.eta_val]
  have e : |i-j| < 1 := by exact_mod_cast z
  have : i=j := by rw [abs_lt] at e; omega
  subst j
  unfold capTime at h
  have hh := mul_left_cancel₀
    (show (if V.ph.rev then (-1:ℝ) else 1) ≠ 0 by split <;> norm_num)
    (add_left_cancel h)
  have d : (2:ℝ) * (Ms V.s + 1) ≠ 0 := by positivity
  have hmn := mul_left_cancel₀ (ne_of_gt FH.B.eta_pos) (div_left_inj' d |>.1 hh)
  exact_mod_cast hmn

theorem of_adm (h : FH.U.GraphOk S.Q S.G)
    (sub : S.V.sites ⊆ S.Q.sites ∧ S.Q.t0 ≤ S.V.t0 ∧ S.V.t1 ≤ S.Q.t1)
    (charge : ∀ e, S.minC ≤ (S.G.edge e).charge)
    (hr : RankOk S.rk) {P : Params} {H : ℝ≥0∞} {lam : Record}
    (a : Admitted P H S.V lam) (p : lam.caps.Perm (capsOf S.rk S.V S.G)) :
    Valid S := by
  have m := a.2.2.1.2.1
  rw [p.length_eq,FH.W.capsOf_len] at m
  have r := hr S.V S.G (by convert m)
  refine ⟨h,sub,charge,?_,?_,?_,?_⟩
  · intro e he
    have hx := a.1 _ (List.mem_of_mem_filter (p.mem_iff.2
      (show capOf S.rk S.V S.G e ∈ capsOf S.rk S.V S.G from
        List.mem_map.2 ⟨e,by simp [he],rfl⟩)))
    exact ⟨hx.1,hx.2.1,hx.2.2.1⟩
  · intro e he
    rw [time_eq]
    exact FH.W.capTime_near _ _ (r.1 e he).2
  · intro e he
    exact (FH.W.cap_ok h.toGraphOk h.base he (r.1 e he).2).2.2.2.1
  intro e i he hi eq
  rw [time_eq,time_eq] at eq
  exact r.2 e i he hi (time_inj (r.1 e he).2 (r.1 i hi).2 eq)

theorem history {v : Node} {o : Site × ℝ} (h : FH.U.EndH v o) :
    baseOf V v = ⌊o.2⌋ ∨ baseOf V v = ⌈o.2⌉ := by
  cases v with
  | station x j =>
    change o.2=(j:ℝ) at h
    left; rw [h,Int.floor_intCast];rfl
  | phys x t a a' s b =>
    cases b with
    | some j => exact h
    | none =>
      change o.2=t at h
      rw [h]
      unfold baseOf
      simp only [Node.base?, Node.time]
      split_ifs <;> simp

#print axioms of_adm
#print axioms history
end Surgery
end FH.RiskF
end

/-
Every replacement still has the original edge label, endpoint history and bounded displacement. Zero edges off the ambient box have no mass contribution.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

def End (v : Fin S.N) (o : Site × ℝ) : Prop :=
  (S.graph.node v).site = o.1 ∧ |(S.graph.node v).time - o.2| ≤ 1 + η/2 ∧ FH.U.EndH (S.graph.node v) o

structure Legal (a : GEdge S.N) : Prop where
  charge : S.minC ≤ a.charge
  lab : a.ne = -1 ∨ a.ne = 0 ∨ a.ne = 1
  kind : EdgeKind a.tl₀ a.hd₀
  tail : S.End a.tl a.tl₀
  head : S.End a.hd a.hd₀

theorem pad_legal {v} (h : S.graph.node v = S.sink) : S.Legal (S.pad v) := by
  have m : S.End v (S.north,0) := by
    unfold End
    rw [h]
    norm_num [sink,Node.site,Node.time,FH.U.EndH,FH.W.eta_val]
  exact ⟨le_rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr ⟨rfl,Or.inl (Or.inl (by simp [pad]))⟩),m,m⟩

theorem base_gap {v : Node} {o : Site × ℝ} (h : FH.U.EndH v o) :
    |(baseOf V v : ℝ)-o.2| ≤ 1 := by
  rw [abs_le]
  rcases history (V:=V) h with h|h
  · rw [h];constructor <;> linarith [Int.floor_le o.2,Int.lt_floor_add_one o.2]
  rw [h];constructor <;> linarith [Int.le_ceil o.2,Int.ceil_lt_add_one o.2]

theorem end_legal (h : Valid S) {i v o}
    (a : ¬ Full S.V S.G i) (hv : v=(S.G.edge i).tl ∨ v=(S.G.edge i).hd)
    (x : (S.G.node v).site=o.1) (t : |(S.G.node v).time-o.2| ≤ 1 + η/2)
    (b : FH.U.EndH (S.G.node v) o) : S.End (S.endpoint i v) o := by
  by_cases hv' : (S.G.node v).In S.V
  · have c : Crossing S.V S.G i := by
      intro hc
      exact a (by rcases hv with rfl|rfl;exact ⟨hv',hc.mp hv'⟩; exact ⟨hc.mpr hv',hv'⟩)
    have eq : S.iv i=v := by
      unfold iv
      rcases hv with rfl|rfl
      · rw [if_neg fun h => a ⟨hv',h⟩]
      rw [if_pos hv']
    unfold End endpoint
    rw [if_pos hv',at_fresh,if_pos c]
    refine ⟨by rw [site_eq,eq,x],?_,?_⟩
    · have k := abs_le.1 (h.near i c)
      rw [eq] at k
      have r := abs_le.1 (base_gap (V:=S.V) b)
      rw [abs_le]
      constructor <;> linarith
    change baseOf S.V (S.G.node (S.iv i)) = ⌊o.2⌋ ∨ _
    simpa only [eq] using (show baseOf S.V (S.G.node v)=⌊o.2⌋ ∨
       baseOf S.V (S.G.node v)=⌈o.2⌉ from history b)
  unfold End endpoint
  rw [if_neg hv',at_old,if_neg hv']
  exact ⟨x,t,b⟩

theorem legal (h : Valid S) (i) : S.Legal (S.graph.edge i) := by
  rcases S.edges i with ⟨i,rfl⟩|⟨v,rfl⟩
  · rw [at_idx,adj]
    split
    · exact S.pad_legal S.at0
    next a =>
      obtain ⟨x,y,t,u⟩ := h.host.ends i
      exact ⟨h.charge i,h.host.lab i,h.host.kind i,
        S.end_legal h a (Or.inl rfl) x t (h.host.hist i).1,
        S.end_legal h a (Or.inr rfl) y u (h.host.hist i).2⟩
  rw [at_ext]
  exact S.pad_legal (S.spare_at v)

#print axioms legal
end Surgery
end FH.RiskF
end

/-
Incidence under local replacement. Every real cap has one edge. Unused positions are legal loops with no isolated node.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

theorem real {v : Fin S.N} (h : S.graph.node v ≠ S.sink) :
    (∃ i,v=S.old i ∧ ¬ (S.G.node i).In S.V ∧ S.graph.node v=S.G.node i) ∨
    ∃ e,v=S.fresh e ∧ Crossing S.V S.G e ∧ S.graph.node v=S.inc e := by
  rcases S.vertices v with rfl|⟨i,rfl⟩|⟨e,rfl⟩
  · exact False.elim (h S.at0)
  · have hi : ¬ (S.G.node i).In S.V := by intro hi;exact h (by simp [hi])
    exact Or.inl ⟨i,rfl,hi,by simp [hi]⟩
  have he : Crossing S.V S.G e := by by_contra he;exact h (by simp [he])
  exact Or.inr ⟨e,rfl,he,by simp [he]⟩

theorem old_touches {v} (h : ¬ (S.G.node v).In S.V) (i) :
    ((S.adj i).tl=S.old v ↔ (S.G.edge i).tl=v) ∧
    ((S.adj i).hd=S.old v ↔ (S.G.edge i).hd=v) := by
  have t (w : Fin S.G.N) : S.endpoint i w = S.old v ↔ w=v := by
    by_cases a : w=v
    · simp [a,endpoint,h]
    unfold endpoint
    split <;> simp only [ne_fo,old_inj,a]
  unfold adj
  split
  next hf =>
    have x : (S.G.edge i).tl ≠ v := fun e => h (e ▸ hf.1)
    have y : (S.G.edge i).hd ≠ v := fun e => h (e ▸ hf.2)
    simp [pad,x,y]
  exact ⟨t _,t _⟩

theorem fresh_touches {e} (h : Crossing S.V S.G e) (i) :
    ((S.adj i).tl=S.fresh e ∨ (S.adj i).hd=S.fresh e) ↔ i=e := by
  by_cases he : i=e
  · subst i
    have a : ¬ Full S.V S.G e := fun a => h ⟨fun _ => a.2,fun _ => a.1⟩
    have c : (S.G.node (S.G.edge e).tl).In S.V ∨ (S.G.node (S.G.edge e).hd).In S.V := by
      unfold Crossing at h
      tauto
    rcases c with c|c <;> simp [adj,a,endpoint,c]
  have p (v) : S.endpoint i v ≠ S.fresh e := by
    unfold endpoint
    split
    · exact fun h => he ((S.fresh_inj).1 h)
    exact S.ne_of _ _
  unfold adj
  split <;> simp [pad,p,he]

def touches {n} (v : Fin n) (a : GEdge n) := a.tl=v ∨ a.hd=v

theorem ext_off {v} (h : S.graph.node v ≠ S.sink) (j) :
    ¬ touches v (S.graph.edge (S.ext j)) := by
  have x : S.spare j ≠ v := fun e => h (e ▸ S.spare_at j)
  simp [at_ext,touches,pad,x]

theorem noiso (h : Valid S) : FH.U.NoIso S.graph := by
  intro v
  by_cases a : S.graph.node v = S.sink
  · refine ⟨S.ext v,Or.inl ?_⟩
    change S.node v = _ at a
    simp [spare,pad,a]
  rcases S.real a with ⟨i,rfl,hi,-⟩|⟨i,rfl,hi,-⟩
  · obtain ⟨e,k⟩ := h.host.noiso i
    exact ⟨S.idx e,by rw [at_idx,(S.old_touches hi e).1,(S.old_touches hi e).2];exact k⟩
  exact ⟨S.idx i,by rw [at_idx]; exact (S.fresh_touches hi i).2 rfl⟩

theorem single (h : Valid S) {v x t a a' s j}
    (k : S.graph.node v = .phys x t a a' s (some j)) :
    s=0 ∧ ∃! e, touches v (S.graph.edge e) := by
  have b : S.graph.node v ≠ S.sink := by rw [k];simp [sink]
  rcases S.real b with ⟨i,rfl,hi,u⟩|⟨i,rfl,hi,u⟩
  · obtain ⟨r,e,y,l⟩ := h.host.cap i x t a a' s j (u.symm.trans k)
    have q (f) : touches (S.old i) (S.graph.edge (S.idx f)) ↔
        (S.G.edge f).tl=i ∨ (S.G.edge f).hd=i := by
      rw [touches,at_idx,(S.old_touches hi f).1,(S.old_touches hi f).2]
    refine ⟨r,S.idx e,(q e).2 y,?_⟩
    intro f hf
    rcases S.edges f with ⟨f,rfl⟩|⟨v,rfl⟩
    · exact congrArg S.idx (l f ((q f).1 hf))
    exact False.elim (S.ext_off b v hf)
  have r : s=0 := by
    rw [u] at k
    simp only [inc,Node.phys.injEq] at k
    exact k.2.2.2.2.1.symm
  refine ⟨r,S.idx i,?_,?_⟩
  · simp only [at_idx];exact (S.fresh_touches hi i).2 rfl
  intro f hf
  rcases S.edges f with ⟨f,rfl⟩|⟨v,rfl⟩
  · rw [at_idx] at hf
    exact congrArg S.idx ((S.fresh_touches hi f).1 hf)
  exact False.elim (S.ext_off b v hf)

#print axioms single
#print axioms noiso
end Surgery
end FH.RiskF
end

/-
Charge and parity at every retained node and newly attached cap. This includes loops and old caps.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

def amt {n} (v : Fin n) (a : GEdge n) := (if a.hd=v then a.ne else 0) -
  if a.tl=v then a.ne else 0
def par {n} (v : Fin n) (a : GEdge n) := (if a.hd=v then a.pe else 0) +
  if a.tl=v then a.pe else 0

theorem flow {v : Fin S.N} : LocalRule S.graph v ↔
    (∑ i, amt v (S.adj i)) = (S.graph.node v).dn - (S.graph.node v).src ∧
    (∑ i, par v (S.adj i)) = (S.graph.node v).dpar := by
  change ((∑ i : Fin S.E, if (S.graph.edge i).hd = v then (S.graph.edge i).ne else 0) -
      (∑ i : Fin S.E, if (S.graph.edge i).tl = v then (S.graph.edge i).ne else 0) = _ ∧
      (∑ i : Fin S.E, par v (S.graph.edge i)) = _) ↔ _
  simp only [E,Fin.sum_univ_add]
  simp [at_idx,at_ext,pad,par,amt,Finset.sum_sub_distrib]

theorem old_flow {v} (h : ¬ (S.G.node v).In S.V) (i) :
    amt (S.old v) (S.adj i) = amt v (S.G.edge i) ∧
      par (S.old v) (S.adj i) = par v (S.G.edge i) := by
  unfold amt par
  simp only [(S.old_touches h i).1,(S.old_touches h i).2]
  by_cases a : Full S.V S.G i
  · have x : (S.G.edge i).tl ≠ v := fun e => h (e ▸ a.1)
    have y : (S.G.edge i).hd ≠ v := fun e => h (e ▸ a.2)
    simp [x,y]
  simp [adj,a]

theorem new_flow {e} (c : Crossing S.V S.G e) :
    amt (S.fresh e) (S.adj e) = FH.U.sneF S.V S.G e ∧
    par (S.fresh e) (S.adj e) = (S.G.edge e).pe := by
  have a : ¬ Full S.V S.G e := fun a => c ⟨fun _ => a.2,fun _ => a.1⟩
  by_cases y : (S.G.node (S.G.edge e).hd).In S.V
  · have x : ¬ (S.G.node (S.G.edge e).tl).In S.V := fun x => c ⟨fun _ => y,fun _ => x⟩
    simp only [adj,if_neg a,endpoint,if_pos y,if_neg x,amt,par,ne_of,if_false,if_true,
      FH.U.sneF,sub_zero,add_zero,and_self]
  have x : (S.G.node (S.G.edge e).tl).In S.V := by unfold Crossing at c;tauto
  simp only [adj,if_neg a,endpoint,if_neg y,if_pos x,amt,par,ne_of,if_false,if_true,
    FH.U.sneF,zero_sub,zero_add,and_self]

theorem rule (h : Valid S) (v) (z : (S.graph.node v).In S.Q) : LocalRule S.graph v := by
  have b : S.graph.node v ≠ S.sink := fun e => S.sink_off (e ▸ z)
  rw [flow]
  rcases S.real b with ⟨i,rfl,hi,u⟩|⟨i,rfl,hi,u⟩
  · rw [u,Finset.sum_congr rfl (fun j _ => (S.old_flow hi j).1),
      Finset.sum_congr rfl (fun j _ => (S.old_flow hi j).2)]
    unfold amt par
    rw [Finset.sum_sub_distrib]
    exact h.host.rule i (u ▸ z)
  have t (j) (a : j ≠ i) : amt (S.fresh i) (S.adj j) = 0 ∧ par (S.fresh i) (S.adj j) = 0 := by
    have m := not_or.mp (mt (S.fresh_touches hi j).1 a)
    simp only [amt,par,if_neg m.1,if_neg m.2,sub_zero,add_zero,and_self]
  have w := FH.B.capLetters_spec S.V.ph.rev (FH.U.sneF S.V S.G i) (S.G.edge i).pe
    (by unfold FH.U.sneF; have := h.host.lab i; split <;> omega)
  rw [u,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ a => (t j a).1),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ a => (t j a).2),
    (S.new_flow hi).1,(S.new_flow hi).2]
  change _ = _ - (0:ℤ) ∧ _
  rw [sub_zero]
  exact ⟨w.1.symm,w.2.symm⟩

#print axioms rule
end Surgery
end FH.RiskF
end

/-
An admitted cut preserves every graph invariant of the repaired interface, including EndH, cap uniqueness and absence of isolated vertices.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

theorem dist (h : Valid S) {v w} (n : v ≠ w) (x : (S.graph.node v).isPhys = true)
    (y : (S.graph.node w).isPhys = true) (hs : (S.graph.node v).site = (S.graph.node w).site) :
    (S.graph.node v).time ≠ (S.graph.node w).time := by
  have u : S.graph.node v ≠ S.sink := by intro z;rw [z] at x;cases x
  have t : S.graph.node w ≠ S.sink := by intro z;rw [z] at y;cases y
  intro ht
  have m : (S.graph.node v).In S.V ↔ (S.graph.node w).In S.V := by
    unfold Node.In;rw [hs,ht]
  rcases S.real u with ⟨i,rfl,hi,b⟩|⟨i,rfl,hi,b⟩ <;>
    rcases S.real t with ⟨j,rfl,hj,c⟩|⟨j,rfl,hj,c⟩ <;> rw [b,c] at hs ht m
  · exact h.host.dist i j (fun e => n (congrArg S.old e)) (b ▸ x) (c ▸ y) hs ht
  · exact hi (m.mpr (h.inside j hj))
  · exact hj (m.mp (h.inside i hi))
  exact n (congrArg S.fresh (h.sep i j hi hj ht))

theorem graph_ok (h : Valid S) : FH.U.GraphOk S.Q S.graph := by
  refine ⟨⟨fun e => (S.legal h e).lab,fun e => (S.legal h e).kind,?_,?_,
    fun v _ => S.noiso h v,fun _ _ _ _ _ _ _ k => S.single h k,
    fun _ _ k => S.dist h k,S.rule h⟩,S.noiso h,?_,?_⟩
  · intro e
    have q := S.legal h e
    exact ⟨q.tail.1,q.head.1,q.tail.2.1,q.head.2.1⟩
  · intro v x t a b s j k
    have m : S.graph.node v ≠ S.sink := by rw [k];simp [sink]
    rcases S.real m with ⟨i,rfl,-,z⟩|⟨e,rfl,-,z⟩
    · exact h.host.src i _ _ _ _ _ _ (z.symm.trans k)
    rw [z] at k
    simp only [inc,Node.phys.injEq] at k
    exact Or.inl k.2.2.2.2.1.symm
  · intro v x t a b s j k
    have m : S.graph.node v ≠ S.sink := by rw [k];simp [sink]
    rcases S.real m with ⟨i,rfl,-,z⟩|⟨e,rfl,hc,z⟩
    · exact h.host.base i _ _ _ _ _ _ (z.symm.trans k)
    rw [z] at k
    simp only [inc,Node.phys.injEq,Option.some.injEq] at k
    rw [← k.2.1,← k.2.2.2.2.2]
    exact h.near e hc
  intro e
  have q := S.legal h e
  exact ⟨q.tail.2.2,q.head.2.2⟩

theorem inner_ok (h : Valid S) : FH.U.GraphOk S.V S.G := by
  exact { h.host with rule := fun i hi => h.host.rule i (node_mono h.sub hi) }

#print axioms graph_ok
#print axioms inner_ok
end Surgery
end FH.RiskF
end

/-
The number of paid full edges and the number of prescribed pins split exactly, including after cap replacement.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

theorem src_zero (e) : (S.graph.node (S.fresh e)).src=0 := by
  rw [at_fresh]
  split <;> rfl

theorem src (h : Valid S) :
    nSrc S.Q S.G = nSrc S.Q S.graph + nSrc S.V S.G := by
  have k (v) :
      (if (S.G.node v).In S.Q ∧ (S.G.node v).src ≠ 0 then (1:ℕ) else 0) =
        (if (S.graph.node (S.old v)).In S.Q ∧ (S.graph.node (S.old v)).src ≠ 0 then 1 else 0) +
        if (S.G.node v).In S.V ∧ (S.G.node v).src ≠ 0 then 1 else 0 := by
    by_cases a : (S.G.node v).In S.V
    · simp [a,node_mono h.sub a,S.sink_off]
    simp [a]
  have z : (S.graph.node (0 : Fin S.N)).src=0 := rfl
  simp only [nSrc,Finset.card_filter]
  conv => rhs; lhs; change (∑ v : Fin ((S.G.N+S.G.E)+1),
    if (S.graph.node v).In S.Q ∧ (S.graph.node v).src ≠ 0 then 1 else 0)
  rw [Fin.sum_univ_succ,Fin.sum_univ_add]
  simp only [z,src_zero,ne_eq,not_true_eq_false,and_false,if_false,Finset.sum_const_zero,
    zero_add,add_zero]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => k v)

theorem full_sub (h : Valid S) {e} (a : Full S.V S.G e) : Full S.Q S.G e :=
  ⟨node_mono h.sub a.1,node_mono h.sub a.2⟩

theorem parent (h : Valid S) {i v} (k : ¬ Full S.V S.G i)
    (hv : v=(S.G.edge i).tl ∨ v=(S.G.edge i).hd) :
    (S.graph.node (S.endpoint i v)).In S.Q ↔ (S.G.node v).In S.Q := by
  by_cases a : (S.G.node v).In S.V
  · have c : Crossing S.V S.G i := by
      intro hc
      exact k (by rcases hv with rfl|rfl;exact ⟨a,hc.mp a⟩; exact ⟨hc.mpr a,a⟩)
    simp only [endpoint,if_pos a,at_fresh,if_pos c,node_mono h.sub (h.inside i c),
      node_mono h.sub a]
  simp [endpoint,a]

theorem at_full (h : Valid S) (i) :
    Full S.Q S.graph (S.idx i) ↔ Full S.Q S.G i ∧ ¬ Full S.V S.G i := by
  by_cases a : Full S.V S.G i
  · refine iff_of_false ?_ (fun b => b.2 a)
    intro k
    have f := k.1
    rw [at_idx,adj,if_pos a] at f
    exact S.sink_off f
  rw [and_iff_left a]
  unfold Full
  rw [at_idx,adj,if_neg a]
  exact and_congr (S.parent h a (Or.inl rfl)) (S.parent h a (Or.inr rfl))

theorem no_full (v) : ¬ Full S.Q S.graph (S.ext v) := by
  simp only [Full,at_ext,pad,spare_at,S.sink_off,false_and,not_false_eq_true]

theorem full_count (h : Valid S) :
    nFull S.Q S.G = nFull S.Q S.graph + nFull S.V S.G := by
  unfold nFull
  simp only [Finset.card_filter]
  conv => rhs; lhs; change ∑ i : Fin (S.G.E+S.N), if Full S.Q S.graph i then 1 else 0
  rw [Fin.sum_univ_add]
  simp only [S.no_full,if_false,Finset.sum_const_zero,add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : Full S.V S.G i
  · simp only [S.at_full h,a,S.full_sub h a,not_true_eq_false,and_false,if_false,if_true,zero_add]
  simp only [S.at_full h,a,not_false_eq_true,and_true,if_false,add_zero]

#print axioms src
#print axioms full_count
end Surgery
end FH.RiskF
end

/-
Across a local replacement only crossing edges need payment. At unit tilt each such edge contributes at most 48 to the relative logarithm.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

variable {b : Fin 3 → ℝ}
theorem unchanged {i} (k : ¬ Full S.V S.G i) (c : ¬ Crossing S.V S.G i) :
    ¬ (S.G.node (S.G.edge i).tl).In S.V ∧ ¬ (S.G.node (S.G.edge i).hd).In S.V := by
  unfold Full at k;unfold Crossing at c
  tauto

theorem fixed_point {i} (k : ¬ Full S.V S.G i) (c : ¬ Crossing S.V S.G i) :
    S.graph.node (S.graph.edge (S.idx i)).tl = S.G.node (S.G.edge i).tl ∧
    S.graph.node (S.graph.edge (S.idx i)).hd = S.G.node (S.G.edge i).hd ∧
    (S.graph.edge (S.idx i)).ne = (S.G.edge i).ne ∧
    (S.graph.edge (S.idx i)).pe = (S.G.edge i).pe := by
  have a := S.unchanged k c
  simp only [at_idx,adj,if_neg k,endpoint,if_neg a.1,if_neg a.2,at_old,and_self]

def val (Q : Box) (G : Graph) (b : Fin 3 → ℝ) (e : Fin G.E) :=
  if Full Q G e then displacement G b e - (G.edge e).charge else 0
theorem at_val (h : Valid S) (hb : n3 b ≤ 1) (i) :
    val S.Q S.G b i ≤ val S.Q S.graph b (S.idx i) + val S.V S.G b i +
      if Crossing S.V S.G i then 48 else 0 := by
  unfold val
  simp only [S.at_full h]
  by_cases k : Full S.V S.G i
  · have c : ¬ Crossing S.V S.G i := fun c => c ⟨fun _ => k.2,fun _ => k.1⟩
    simp [k,S.full_sub h k,c]
  have p : (S.graph.edge (S.idx i)).charge = (S.G.edge i).charge := by
    rw [at_idx,adj,if_neg k]
  by_cases q : Full S.Q S.G i
  · simp only [q,k,true_and,not_false_eq_true,if_true,if_false,add_zero,p]
    by_cases c : Crossing S.V S.G i
    · rw [if_pos c]
      have u := abs_le.1 (displacement_le h.host.toGraphOk hb i)
      have v := abs_le.1 (displacement_le (S.graph_ok h).toGraphOk hb (S.idx i))
      linarith
    obtain ⟨x,y,n,-⟩ := S.fixed_point k c
    unfold displacement
    simp only [x,y,n,if_neg c,add_zero,le_refl]
  simp only [q,k,false_and,if_false,add_zero,zero_add]
  split <;> norm_num

theorem net_fee (h : Valid S) (hb : n3 b ≤ 1) :
    net S.Q S.G (displacement S.G b) ≤
    net S.Q S.graph (displacement S.graph b) + net S.V S.G (displacement S.G b) +
    48 * (capsOf S.rk S.V S.G).length := by
  have ee : net S.Q S.graph (displacement S.graph b) =
      ∑ i, val S.Q S.graph b (S.idx i) := by
    change (∑ j : Fin (S.G.E+S.N), val S.Q S.graph b j) = _
    rw [Fin.sum_univ_add]
    have f (v) : val S.Q S.graph b (S.ext v) = 0 := if_neg (S.no_full v)
    simp only [f,Finset.sum_const_zero,add_zero]
  have ex : 48 * ((capsOf S.rk S.V S.G).length:ℝ) =
      ∑ i, if Crossing S.V S.G i then (48:ℝ) else 0 := by
    rw [FH.W.capsOf_len,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [ee,ex]
  have m := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => S.at_val h hb i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at m
  exact m

#print axioms net_fee
end Surgery
end FH.RiskF
end
