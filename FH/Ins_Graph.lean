/-
FH.Ins_Graph. Admissible marked insertion with an arbitrary existing graph, for almost every choice of selected times.
-/
import FH.Ins_Incidence
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

def Apart (G L : Graph) : Prop := ∀ v u, (G.node v).isPhys → (L.node u).isPhys →
  (G.node v).time ≠ (L.node u).time

theorem both_ok (a : U.GraphOk Q G) (b : U.GraphOk Q L) (t : Apart G L) :
    U.GraphOk Q (join G L) := by
  have ni := noiso a.noiso b.noiso
  refine ⟨⟨?_,?_,?_,?_,fun v _ => ni v,?_,?_,?_⟩,ni,?_,?_⟩
  · intro i
    rcases edges i with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa only [edge_l,reindex] using a.lab i
    simpa only [edge_r,reindex] using b.lab i
  · intro i
    rcases edges i with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa only [edge_l,reindex] using a.kind i
    simpa only [edge_r,reindex] using b.kind i
  · intro i
    rcases edges i with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa only [join,reindex,Fin.append_left] using a.ends i
    simpa only [join,reindex,Fin.append_right] using b.ends i
  · intro v x u y z s j e
    rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [node_l] at e;exact a.src _ _ _ _ _ _ _ e
    rw [node_r] at e;exact b.src _ _ _ _ _ _ _ e
  · intro v x u y z s j e
    rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [node_l] at e
      obtain ⟨p,q⟩ := a.cap _ _ _ _ _ _ _ e
      exact ⟨p,single_l (G:=G) (L:=L) (v:=i) q⟩
    rw [node_r] at e
    obtain ⟨p,q⟩ := b.cap _ _ _ _ _ _ _ e
    exact ⟨p,single_r (G:=G) (L:=L) (v:=i) q⟩
  · intro v u neq m n p
    rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases nodes u with ⟨j,rfl⟩|⟨j,rfl⟩
    all_goals simp only [node_l,node_r] at m n p ⊢
    · exact a.dist i j (fun e => neq (congrArg _ e)) m n p
    · exact t i j m n
    · exact (t j i n m).symm
    exact b.dist i j (fun e => neq (congrArg _ e)) m n p
  · intro v hv
    rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [node_l] at hv;exact (rule_l ..).mpr (a.rule i hv)
    rw [node_r] at hv;exact (rule_r ..).mpr (b.rule i hv)
  · intro v x u y z s j e
    rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [node_l] at e;exact a.base _ _ _ _ _ _ _ e
    rw [node_r] at e;exact b.base _ _ _ _ _ _ _ e
  intro i
  rcases edges i with ⟨i,rfl⟩|⟨i,rfl⟩
  · simpa only [join,reindex,Fin.append_left] using a.hist i
  simpa only [join,reindex,Fin.append_right] using b.hist i

def NewTimes (G : Graph) (ts : Fin n → ℝ) := ∀ i v, ts i ≠ (G.node v).time

theorem disjoint_time (p : NewTimes G ts) : Apart G (inserted ts ev Λ) := by
  intro v u _ hu
  rcases vertex u with ⟨i,d,rfl|rfl⟩
  · simp only [inserted,node_phys,nd,Node.time]
    exact (p i v).symm
  simp only [inserted,node_stat,Node.isPhys,Bool.false_eq_true] at hu

theorem insert_ok (a : U.GraphOk Q G) (p : NewTimes G ts) (ht : StrictMono ts)
    (he : ∀ i, Interior Q (ts i) (ev i)) :
    U.GraphOk Q (join G (inserted ts ev Λ)) :=
  both_ok a (graph_ok he ht) (disjoint_time p)
#print axioms both_ok
#print axioms insert_ok
end FH.Ins
