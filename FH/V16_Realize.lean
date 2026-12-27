/- Realize a pointwise subgradient by an actual Sobolev potential. -/
import FH.V16_Grad
import FH.V16_Cauchy
import FH.V16_Contact
import FH.V16_Work
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem realized {s : ℕ → V → V} (h : E1 q cq Cq) (hJ : L2v Q J)
    (hs : Tracks q J s) (hp : L2v Q p) (lim : Strong s p) :
    price q J ≤ work q J p := by
  let C := (en Q J + 2*cq)/cq^2
  let K := modulus Cq J C
  have z : 0 ≤ K := by
    have := h.Cpos
    have := h.pos
    have := en_nn Q J
    unfold K modulus C;positivity
  refine le_of_forall_pos_le_add ?_
  intro ε e
  let t := min 1 (ε/(K+1))
  have o : 0 < t := lt_min one_pos (by positivity)
  have t₁ : t ≤ 1 := min_le_left ..
  have t₂ : t*(K+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right ..)
  obtain ⟨m,v⟩ := lim _ o
  obtain ⟨n,⟨a,_⟩,b⟩ := ((hs _ o).and (eventually_ge_atTop m)).exists
  have u := change_work h hJ a.reg hp (a.control h hJ t₁) o t₁ (v n b)
  change work q J (s n) ≤ work q J p + K*t at u
  linarith [a.2]

theorem Budget.potential (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ)
    (hl : lam ≠ 0) : ∃ u p, W12 Q u p ∧ ∀ᵐ x ∂volume.restrict Q, Sub q (p x) (J x) := by
  obtain ⟨s,t,v⟩ := track (h.bounded hd hl)
  obtain ⟨u,p,a,b⟩ := grad_closed v (t.cauchy hd.1 h.energy)
  exact ⟨u,p,a,contact hd.1 h.energy a.gr (realized hd.1 h.energy t a.gr b)⟩

#print axioms Budget.potential
end FHE.V16
