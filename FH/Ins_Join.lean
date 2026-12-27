/-
FH.Ins_Join. Ordered disjoint union of the original graph and the graph encoding the selected moves.
-/
import FH.F7_Charges
import FH.DT_Zw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

def reindex {m k : ℕ} (i : Fin m → Fin k) (e : GEdge m) : GEdge k :=
  ⟨i e.tl,i e.hd,e.ne,e.pe,e.tl₀,e.hd₀,e.locHd,e.charge⟩

def join (G L : Graph) : Graph where
  N := G.N+L.N
  node := Fin.append G.node L.node
  E := G.E+L.E
  edge := Fin.append (fun i => reindex (Fin.castAdd L.N) (G.edge i))
    (fun i => reindex (Fin.natAdd G.N) (L.edge i))

theorem ne_lr {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro e
  have p := congrArg Fin.val e
  change i.val = m+j.val at p;omega

theorem ne_rl {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.natAdd m j ≠ Fin.castAdd n i := (ne_lr i j).symm

theorem node_l (G L : Graph) (v : Fin G.N) : (join G L).node (Fin.castAdd L.N v) = G.node v :=
  by simp only [join,Fin.append_left]
theorem node_r (G L : Graph) (v : Fin L.N) : (join G L).node (Fin.natAdd G.N v) = L.node v :=
  by simp only [join,Fin.append_right]
theorem edge_l (G L : Graph) (i : Fin G.E) :
    (join G L).edge (Fin.castAdd L.E i) = reindex (Fin.castAdd L.N) (G.edge i) :=
  by simp only [join,Fin.append_left]
theorem edge_r (G L : Graph) (i : Fin L.E) :
    (join G L).edge (Fin.natAdd G.E i) = reindex (Fin.natAdd G.N) (L.edge i) :=
  by simp only [join,Fin.append_right]

theorem rule_l (G L : Graph) (v : Fin G.N) :
    LocalRule (join G L) (Fin.castAdd L.N v) ↔ LocalRule G v := by
  simp only [LocalRule,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    reindex,Fin.castAdd_inj,ne_rl,if_false,Finset.sum_const_zero,add_zero]

theorem rule_r (G L : Graph) (v : Fin L.N) :
    LocalRule (join G L) (Fin.natAdd G.N v) ↔ LocalRule L v := by
  simp only [LocalRule,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    reindex,Fin.natAdd_inj,ne_lr,if_false,Finset.sum_const_zero,zero_add]

theorem finL (m n : ℕ) : List.finRange (m+n) =
    (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map]
  change List.ofFn (id : Fin (m+n) → Fin (m+n)) = _
  rw [List.ofFn_add]
  rfl
#print axioms rule_l
#print axioms finL
end FH.Ins
