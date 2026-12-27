/-
  A fixed list works at every sufficiently refined level. Both interpolation and residual wall charges tend to zero.
-/
import FH.SH_VList
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {c C M Λ ε ρ T : ℝ} {l : FluxSys_D}

def Grid (l : FluxSys_D) (q : V → ℝ) (Λ ε ε₁ C₁ : ℝ) {N : ℕ} (v : Fin N → V) (n : ℕ) : Prop :=
  ∃ (g : K3 → FH.Face → ℝ) (b : K3 → ℝ) (K : Finset K3) (kE : K3 → Fin N),
    CubeField l n g b ∧ ExpCubes n g v ε K kE ∧
    ∑ k ∈ K, (qstar q (v (kE k)) + ε₁) / 8 ^ n +
      Λ * ∑ k ∈ cubes n \ K, b k ^ 2 / 8 ^ n ≤ C₁

theorem resolve (h : FHE.E1 q c C) (hl : FH.E14 l) (ht : FH.tot l = 0)
    (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hρ : 0 < ρ) (hm : Nonempty (Slope q M))
    (hp : Prepared l q M (rate Λ M (ε/4)) (8*Λ) T) :
    ∃ N : ℕ, ∃ u : Fin N → Slope q M,
      ∀ᶠ n in atTop, Grid l q Λ ε (ρ/4) (T+ρ) (fun i => (u i).v) n := by
  obtain ⟨U,D,j,hu,hn,hi,hc,ho⟩ := hp
  obtain ⟨N,hN,u,hs⟩ := slope_list h hΛ hε (show 0 ≤ ρ/4 by positivity) hm hu hi ho l
  letI := hN
  refine ⟨N,u,?_⟩
  let A := rate Λ M (ε/4)
  have ha : 0 ≤ A := rate_nn hΛ
  obtain ⟨δ,hδ,ha'⟩ := allowance hρ ha
  have hd := (debt_lim hl).const_mul Λ
  rw [mul_zero] at hd
  filter_upwards [interp hl ht hu hn (Real.sqrt_pos_of_pos hδ),eventually_gt_atTop j,
    hd.eventually_le_const (by positivity : 0 < ρ/4)] with n hn' hj hg
  obtain ⟨φ,hb,hw,he⟩ := hn'
  obtain ⟨K,kE,hex,hb'⟩ := select (hs n hj φ)
  refine ⟨side φ,anchor n l φ,K,kE,table_field hb hw,hex,hb'.trans ?_⟩
  rw [total hi hu]
  rw [Real.sq_sqrt hδ.le] at he
  have h' := (mul_le_mul_of_nonneg_left he ha).trans ha'
  unfold A at h'
  linarith only [hρ,h',hc,hg]

#print axioms resolve
end FH.QG.SH.VF
