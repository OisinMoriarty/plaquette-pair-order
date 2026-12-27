/- A minimum-energy sequence for the Fenchel gap converges strongly. -/
import FH.V16_Threshold
import FH.V16_Mid
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Tracks (q : V → ℝ) (J : V → V) (s : ℕ → V → V) :=
  ∀ ε > 0, ∀ᶠ n in atTop, Near q J ε (s n) ∧ en Q (s n) ≤ sInf (budgets q J) + ε

theorem track (h : (budgets q J).Nonempty) : ∃ s, Tracks q J s ∧ ∀ n, ∃ u, W12 Q u (s n) := by
  have near (ε : ℝ) (e : 0 < ε) :
      ∃ p, Near q J ε p ∧ en Q p ≤ sInf (budgets q J) + ε := by
    obtain ⟨T,t,d⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (sInf (budgets q J)) e)
    obtain ⟨p,hp,r⟩ := t ε e
    exact ⟨p,hp,r.trans d.le⟩
  choose s v t using fun n : ℕ => near (1/(n+1)) (by positivity)
  refine ⟨s,?_,fun n => (v n).1⟩
  intro ε e
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e] with n b
  exact ⟨(v n).enlarge b,(t n).trans (add_le_add le_rfl b)⟩

theorem Tracks.cauchy {s : ℕ → V → V} (v : Tracks q J s) (hq : E1 q cq Cq) (hJ : L2v Q J)
    (ε : ℝ) (e : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, Real.sqrt (en Q fun x => s n x - s m x) ≤ ε := by
  obtain ⟨η,a,l⟩ := budgets_low (q:=q) (J:=J) (by positivity : 0 < ε^2/8)
  obtain ⟨N,t⟩ := eventually_atTop.mp (v (min η (ε^2/8)) (by positivity))
  refine ⟨N,fun n hn m hm => Real.sqrt_le_iff.mpr ⟨e.le,?_⟩⟩
  obtain ⟨p,k⟩ := t n hn
  obtain ⟨p',k'⟩ := t m hm
  have y := l _ ((p.mid p' hq hJ).enlarge (min_le_left ..))
  rw [parallelogram p.reg p'.reg]
  linarith [min_le_right η (ε^2/8)]

#print axioms track
#print axioms Tracks.cauchy
end FHE.V16
