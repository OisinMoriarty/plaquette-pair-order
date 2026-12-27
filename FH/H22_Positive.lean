import FH.H22_Constant
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def Capped (Q : Box) (φ : Energy) (L : ℝ) :=
  ∀ x ∈ Q.sites, ∀ t ∈ Set.Icc Q.t0 Q.t1, |φ x t| ≤ L

theorem src_abs (h : FH.GraphOk Q G) (v : Fin G.N) :
    |((G.node v).src:ℝ)| ≤ 1 := by
  cases a : G.node v with
  | station => simp [Node.src]
  | phys x y l l' s b =>
    rcases h.src _ _ _ _ _ _ _ a with rfl|rfl|rfl <;> simp [Node.src]

theorem src_le (h : FH.GraphOk Q G) (z : Capped Q φ L) :
    |dotNodes Q G φ Node.src| ≤ nSrc Q G * L := by
  rw [dotNodes,nSrc,←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro v _
  rw [atQ]
  by_cases e : (G.node v).In Q
  · by_cases k : (G.node v).src = 0
    · simp [e,k]
    · rw [if_pos e,if_pos ⟨e,k⟩,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (src_abs h v)).trans
        (z _ e.1 _ ⟨e.2.1.le,e.2.2.le⟩)
  · simp [e]

theorem free_le (h : Genuine rk c w fl) (z : Capped w.Q φ L) :
    |B.pinWork φ fl.2.1 fl.2.2| ≤ nPins fl * L := by
  rw [B.pinWork,nPins,←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i _
  have m := h.moves i
  cases a : fl.2.2 i with
  | move => simp [FreeEvent.isPin]
  | pin x l l' =>
    rw [a] at m
    have e : |((l'.n - l.n : ℤ):ℝ)| = 1 := by exact_mod_cast B.pin_abs m.2
    simp only [FreeEvent.isPin,ite_true,B.evWork,abs_mul,e,one_mul]
    exact z _ m.1 _ ⟨(h.timed.2 i).1.le,(h.timed.2 i).2.le⟩

#print axioms src_le
#print axioms free_le
end FH.H22
