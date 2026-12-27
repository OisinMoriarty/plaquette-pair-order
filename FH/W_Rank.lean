/-
FH.W_Rank: the rank rule of Parts F and G as the rank rule of B.D3. `rkF rk₀` is the rule of Part B (`FH.B.RankRule`) read on the graphs of Part F. If `rk₀` is the rule of
B.D3 (`FH.B.RankOk`) and reads only the crossing edges of the cube (`FH.BR.RankLoc`), then `FH.RankOk (rkF rk₀)` (Lemma B.3(4): ranks distinct, in `1..M_s`) and
`FHGR.RkCh` (ranks do not read charges) are PROVED. Such a rule exists (`FH.BR.rank_exists_loc`). No axioms, no `sorry`.
-/
import FH.BR_Rank
import FH.T_Transl
import FH.GR_7
noncomputable section
namespace FH.W
open FH Classical

def nB : FH.Node → FH.B.Node | .station x j => .station x j | .phys x u a a' s b => .phys x u a a' s b
theorem nB_In (Q : Box) (v : FH.Node) : (nB v).In Q ↔ v.In Q := by cases v <;> rfl
/-- a graph of Part F as a graph of Part B; the end data `tl₀, hd₀` are not read by a local rank rule -/
def toB (G : FH.Graph) : FH.B.Graph where
  V := (Finset.range G.N).image .orig
  node := fun n => match n with
    | .orig i => if h : i < G.N then nB (G.node ⟨i, h⟩) else .station (0, 0) 0
    | .cap _ _ => .station (0, 0) 0
  E := Finset.range G.E
  tl := fun e => .orig (if h : e < G.E then (G.edge ⟨e, h⟩).tl else 0)
  hd := fun e => .orig (if h : e < G.E then (G.edge ⟨e, h⟩).hd else 0)
  ne := fun e => if h : e < G.E then (G.edge ⟨e, h⟩).ne else 0
  pe := fun e => if h : e < G.E then (G.edge ⟨e, h⟩).pe else 0
  tl₀ := fun e => if h : e < G.E then ⟨(G.edge ⟨e, h⟩).tl₀.1, (G.edge ⟨e, h⟩).tl₀.2, true⟩ else ⟨(0, 0), 0, true⟩
  hd₀ := fun e => if h : e < G.E then ⟨(G.edge ⟨e, h⟩).hd₀.1, (G.edge ⟨e, h⟩).hd₀.2, true⟩ else ⟨(0, 0), 0, true⟩
  locHd := fun e => if h : e < G.E then (G.edge ⟨e, h⟩).locHd else true
  charge := fun e => if h : e < G.E then (G.edge ⟨e, h⟩).charge else 0
def rkF (rk₀ : FH.B.RankRule) : FH.RankRule := fun Q G e => rk₀ Q (toB G) e

theorem node_tl (G : FH.Graph) (e : Fin G.E) : (toB G).node ((toB G).tl e) = nB (G.node (G.edge e).tl) := by simp [toB]
theorem node_hd (G : FH.Graph) (e : Fin G.E) : (toB G).node ((toB G).hd e) = nB (G.node (G.edge e).hd) := by simp [toB]
theorem cross_iff (Q : Box) (G : FH.Graph) (e : Fin G.E) : (e : ℕ) ∈ (toB G).crossing Q ↔ FH.Crossing Q G e := by
  have m : (e : ℕ) ∈ (toB G).E := Finset.mem_range.2 e.2
  unfold FH.B.Graph.crossing
  rw [Finset.mem_filter]
  unfold FH.B.Graph.Crossing FH.B.Graph.Inner FH.B.Graph.end_ FH.Crossing
  simp only [Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, node_tl, node_hd, nB_In, m, true_and]
  tauto

theorem cross_card (Q : Box) (G : FH.Graph) : ((toB G).crossing Q).card = (Finset.univ.filter (FH.Crossing Q G)).card := by
  symm
  refine Finset.card_bij (fun e _ => (e : ℕ)) (fun e he => (cross_iff Q G e).2 (Finset.mem_filter.1 he).2) (fun a _ b _ h => Fin.ext h) fun n hn => ?_
  have h : n < G.E := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
  exact ⟨⟨n, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (cross_iff Q G ⟨n, h⟩).1 hn⟩, rfl⟩

/-- Lemma B.3(4) for the rule of B.D3 -/
theorem rankOk_of {B : ℕ} {rk₀ : FH.B.RankRule} (h : FH.B.RankOk B rk₀) : FH.RankOk (rkF rk₀) := by
  intro Q G hc
  rw [show (Finset.univ.filter (FH.Crossing Q G)).card = ((toB G).crossing Q).card by rw [cross_card]] at hc
  obtain ⟨b1, b2, -⟩ := h.bij Q (toB G)
  refine ⟨fun e he => ?_, fun e e' he he' hr => Fin.ext (b2 (Finset.mem_coe.2 ((cross_iff Q G e).2 he)) (Finset.mem_coe.2 ((cross_iff Q G e').2 he')) hr)⟩
  have := b1 (Finset.mem_coe.2 ((cross_iff Q G e).2 he))
  exact ⟨this.1, this.2.trans hc⟩

/-- charges are not read -/
theorem rkCh_of {rk₀ : FH.B.RankRule} (h : FH.BR.RankLoc rk₀) : FHGR.RkCh (FH.T.pull (rkF rk₀)) := by
  intro Q G e
  have s : FH.BR.SameCross Q (toB (FH.T.tG (FHGR.lowG G))) (toB (FH.T.tG G)) := by constructor <;> intros <;> rfl
  exact congrFun (h Q _ _ s) (e : ℕ)
#print axioms rankOk_of
#print axioms rkCh_of
end FH.W
