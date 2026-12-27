/- Only continuous vector probes and smooth scalar corrections are needed. -/
import FH.V16_Density
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Probes (q : V → ℝ) (J : V → V) (C : ℝ) :=
  ∀ f : V → V, Continuous f → work q J f ≤ C

def Wall (ℓ : (V → ℝ) → ℝ) (σ : ℝ) (lam : ℝ≥0∞) (J : V → V) (D : ℝ) :=
  ∀ ψ, Strict σ lam ψ → ℓ ψ - ip Q J (grad ψ) ≤ D

theorem Probes.bound (t : Probes q J C) (h : E1 q cq Cq) (hJ : L2v Q J) :
    price q J ≤ C := by
  have v : 0 ≤ C := by simpa [work,ip,dot,h.F0] using t _ (continuous_const (y:=(0:V)))
  refine (ENNReal.ofReal_le_ofReal_iff v).mp ?_
  unfold price
  refine (conj_int h hJ).2.symm.trans_le ?_
  refine cost_le h hJ ?_
  intro p hp
  let K := modulus Cq J (en Q p)
  have z : 0 ≤ K := by
    have := h.Cpos
    have := en_nn Q p
    unfold K modulus;positivity
  refine le_of_forall_pos_le_add ?_
  intro ε e
  let d := min 1 (ε/(K+1))
  have o : 0 < d := lt_min one_pos (by positivity)
  have b : d*(K+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right ..)
  obtain ⟨r,hr,w⟩ := dense hp o
  refine (change_work h hJ hp (L2v_cont hr) le_rfl o (min_le_left ..) w).trans ?_
  change work q J r + K*d ≤ C+ε
  linarith [t r hr]

theorem of_probes (hd : Dat q cq Cq ℓ N σ) (hl : lam ≠ 0) (hJ : L2v Q J)
    (t : Probes q J C) (s : Wall ℓ σ lam J D)
    (e : C + D ≤ (Cl q ℓ σ lam).toReal) : Current q cq Cq N J := by
  have b : Budget q ℓ σ lam J := ⟨hJ,fun ψ v => by linarith [s ψ v,t.bound hd.1 hJ]⟩
  exact ⟨hd.1,hJ,b.source_free hd hl,b.bound hd hl,b.potential hd hl⟩

#print axioms of_probes
end FHE.V16
