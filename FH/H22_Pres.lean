import FH.H22_Balance
import FH.H22_Lists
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

def pulse (φ : Energy) (a : Action) := (a.u.dn:ℝ)*φ a.u.x a.t

def retained (φ : Energy) (lam : Record) :=
  ((lam.acts.filter (fun a => a.kind ≠ .cap)).map (pulse φ)).sum

theorem pres (Q : Box) (G : Graph) (φ : Energy) (lam : Record) :
    B.work φ (presG Q lam G) = retained φ lam + dotNodes Q G φ Node.dn := by
  rw [presG,B.work_append,node_work,from_range]
  congr 1
  · simp [B.work,retained,Function.comp_def];rfl
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases z : (G.node v).In Q <;> simp [atQ,z,valueAt]

theorem pres_ok (h : WellFormed Q lam) (G : Graph) (a : Timed) (ha : a ∈ presG Q lam G) :
    (∀ u ∈ a.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ a.t ∧ a.t ≤ Q.t1 := by
  unfold presG at ha
  rcases List.mem_append.mp ha with z|z
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp z
    obtain ⟨r,q,p,-⟩ := h b (List.mem_filter.mp hb).1
    exact ⟨by simpa using r,q.le,p.le⟩
  · obtain ⟨v,hv,hv'⟩ := List.mem_filterMap.mp z
    have k := of_decide_eq_true (List.mem_filter.mp hv).2
    cases e : G.node v with
    | station => rw [e] at hv'; simp [Node.timed?] at hv'
    | phys x t a₁ a₂ s l =>
      rw [e] at hv' k
      simp only [Node.timed?,Option.some.injEq] at hv'
      subst a
      exact ⟨by simpa using k.1,k.2.1.le,k.2.2.le⟩

#print axioms pres
#print axioms pres_ok
end FH.H22
