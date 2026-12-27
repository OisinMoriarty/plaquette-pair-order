/-
  The list of slopes is chosen once on the coarse partition, before choosing any refined grid.
-/
import FH.SH_VPay
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {c C M Λ ε ε₁ : ℝ} {j : ℕ} {U : V → V} {D : V → ℝ} {l : FluxSys_D}

theorem slope_list (h : FHE.E1 q c C) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hε₁ : 0 ≤ ε₁)
    (hm : Nonempty (Slope q M)) (hu : L2v Q U) (hi : IntegrableOn D Q)
    (ho : ∀ p ∈ lev j, Offer q M (rate Λ M (ε/4)) (8*Λ) U D p) (l : FluxSys_D) :
    ∃ N : ℕ, Nonempty (Fin N) ∧ ∃ u : Fin N → Slope q M,
      ∀ n > j, ∀ φ : Table, ∀ k : Cx n,
        Rated q Λ ε ε₁ n (side φ) (anchor n l φ) (ceiling D (rate Λ M (ε/4)) Λ ε₁ n φ U l)
          (fun i => (u i).v) (key k) := by
  classical
  choose a ha hd using fun k : Cx j => ho (block k) (block_mem k)
  let e := Fintype.equivFin (Cx j)
  let u := fun i => (a (e.symm i)).getD hm.some
  refine ⟨_,⟨e (fun _ => ⟨0,by positivity⟩)⟩,u,fun n hn φ k => ?_⟩
  obtain ⟨i,hh⟩ := owner (block_mem k) hn.le
  have sub := (K.mem_desc.1 hh).2
  have hp := fun x (hx : x ∈ cell n k) => hd i x (sub (cell_in hx))
  have hw := (RT_bdd n φ).L2
  cases hei : a i with
  | none =>
    rw [hei] at hp
    exact bad_rate hε₁ k (absent hw hu hΛ hi k hp)
  | some α =>
    rw [hei] at hp
    have hdeep := deep (ha i (by simp [hei])) hn sub
    rcases offered h hw hu hΛ (by positivity : 0 < ε/4) hi k α hp with ⟨he,hc⟩|he
    · have eu : u (e i) = α := by simp [u,hei]
      refine good_rate hΛ k (e i) hdeep hε ?_ ?_ <;> simp only [eu] <;> assumption
    · exact bad_rate hε₁ k he

#print axioms slope_list
end FH.QG.SH.VF
