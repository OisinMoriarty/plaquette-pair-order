/-
FH.Ins_Amounts. The two edge sums split exactly and insertion keeps the number of prescribed sources unchanged.
-/
import FH.Ins_Graph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

theorem charges (Q : Box) (G L : Graph) :
    price Q (join G L) = price Q G + price Q L := by
  simp only [price,Full,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right,reindex]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> split_ifs <;> rfl

theorem fields (Q : Box) (G L : Graph) (b : Fin 3 → ℝ) :
    edgeX Q 1 (join G L) (fun _ => b) =
      edgeX Q 1 G (fun _ => b) + edgeX Q 1 L (fun _ => b) := by
  simp only [edgeX,Full,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right,reindex]

theorem src_add (Q : Box) (G L : Graph) :
    nSrc Q (join G L) = nSrc Q G + nSrc Q L := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add]
  simp only [nSrc,← Finset.sum_boole,join,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem src_ins (Q : Box) (G : Graph) :
    nSrc Q (join G (inserted ts ev Λ)) = nSrc Q G := by
  rw [src_add,add_eq_left]
  apply Finset.card_eq_zero.2
  exact Finset.filter_eq_empty_iff.2 fun v _ a => a.2 (node_free (ev:=ev) (ts:=ts) v).1

theorem price_ok {m : ℝ} (h : ∀ i, m ≤ (G.edge i).charge) (hΛ : m ≤ Λ) :
    ∀ i, m ≤ ((join G (inserted ts ev Λ)).edge i).charge := by
  intro i
  rcases edges i with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [edge_l];exact h i
  rw [edge_r]
  exact hΛ.trans_eq (price_edge i).symm

theorem field_lb {b : Fin 3 → ℝ} (h : FH.GraphOk Q L) (hb : n3 b ≤ 1) :
    -(24:ℝ)*L.E ≤ edgeX Q 1 L (fun _ => b) := by
  have e : -(24:ℝ)*L.E = ∑ _i : Fin L.E, -(24:ℝ) := by simp [mul_comm]
  rw [e,edgeX]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact (abs_le.mp (QG.SH.MF.displacement_le h hb i)).1
  norm_num

def gain (Q : Box) (G : Graph) (b : Fin 3 → ℝ) := edgeX Q 1 G (fun _ => b) - price Q G

theorem gain_ins {b : Fin 3 → ℝ} (he : ∀ i, Interior Q (ts i) (ev i)) (ht : StrictMono ts)
    (hΛ : 0 ≤ Λ) (hb : n3 b ≤ 1) :
    gain Q G b ≤ gain Q (join G (inserted ts ev Λ)) b + (3*Λ+72)*n := by
  have p : price Q (inserted ts ev Λ) ≤ 3*Λ*n := charge_bound hΛ
  have e := field_lb (oldgraph (Λ:=Λ) he ht) hb
  rw [show (inserted ts ev Λ).E = n+(n+n) from rfl] at e
  push_cast at e
  rw [gain,gain,charges,fields]
  linarith only [p,e]
#print axioms gain_ins
#print axioms src_ins
end FH.Ins
