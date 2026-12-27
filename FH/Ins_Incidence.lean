/-
FH.Ins_Incidence. The combined graph retains unique incidence at caps and has no isolated nodes.
-/
import FH.Ins_Join
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

theorem nodes (v : Fin (join G L).N) :
    (∃ i : Fin G.N, v = Fin.castAdd L.N i) ∨ (∃ i : Fin L.N, v = Fin.natAdd G.N i) :=
  Fin.addCases (m:=G.N) (n:=L.N)
    (motive:=fun v => (∃ i : Fin G.N, v = Fin.castAdd L.N i) ∨ (∃ i : Fin L.N, v = Fin.natAdd G.N i))
    (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) v

theorem edges (v : Fin (join G L).E) :
    (∃ i : Fin G.E, v = Fin.castAdd L.E i) ∨ (∃ i : Fin L.E, v = Fin.natAdd G.E i) :=
  Fin.addCases (m:=G.E) (n:=L.E)
    (motive:=fun v => (∃ i : Fin G.E, v = Fin.castAdd L.E i) ∨ (∃ i : Fin L.E, v = Fin.natAdd G.E i))
    (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) v

def incident (G : Graph) (v : Fin G.N) (i : Fin G.E) :=
  (G.edge i).tl = v ∨ (G.edge i).hd = v

theorem single_l {v : Fin G.N} (h : ∃! e, incident G v e) :
    ∃! e, incident (join G L) (Fin.castAdd L.N v) e := by
  obtain ⟨i,h,u⟩ := h
  refine ⟨Fin.castAdd L.E i,?_,?_⟩
  · simpa only [incident,join,Fin.append_left,reindex,Fin.castAdd_inj] using h
  intro e he
  rcases edges e with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact congrArg _ (u j (by simpa only [incident,join,Fin.append_left,reindex,Fin.castAdd_inj] using he))
  simp only [incident,join,Fin.append_right,reindex,ne_rl,or_self] at he

theorem single_r {v : Fin L.N} (h : ∃! e, incident L v e) :
    ∃! e, incident (join G L) (Fin.natAdd G.N v) e := by
  obtain ⟨i,h,u⟩ := h
  refine ⟨Fin.natAdd G.E i,?_,?_⟩
  · simpa only [incident,join,Fin.append_right,reindex,Fin.natAdd_inj] using h
  intro e he
  rcases edges e with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp only [incident,join,Fin.append_left,reindex,ne_lr,or_self] at he
  exact congrArg _ (u j (by simpa only [incident,join,Fin.append_right,reindex,Fin.natAdd_inj] using he))

theorem noiso (h : U.NoIso G) (s : U.NoIso L) : U.NoIso (join G L) := by
  intro v
  rcases nodes v with ⟨i,rfl⟩|⟨i,rfl⟩
  · obtain ⟨e,t⟩ := h i
    exact ⟨Fin.castAdd L.E e,by simpa only [join,Fin.append_left,reindex,Fin.castAdd_inj] using t⟩
  obtain ⟨e,t⟩ := s i
  exact ⟨Fin.natAdd G.E e,by simpa only [join,Fin.append_right,reindex,Fin.natAdd_inj] using t⟩
#print axioms single_l
#print axioms noiso
end FH.Ins
