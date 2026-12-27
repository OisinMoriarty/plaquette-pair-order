/-
Identify the charges with the HI.nF operators, in the actual PA site basis,
and transport the microscopic balance to the HI.Link indexing used by H11.
-/
import FH.C86F_Letters
import FH.P_Tie
import FH.PB_A16e

open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
noncomputable section
namespace FH.C86F

variable {D : Local} {s : FHG.Shape}

/-- Doubled on-site charge, including failed labels. This identity uses
the basis eigenvalue axioms and does not require that a label is successful. -/
theorem q_matrix (b : SBas D) (x : s.V) :
    sit b s (two (qq x)) = diagonal (fun α => (b.q (α x) : ℂ)) := by
  rw [sit, PB.Um_q, Matrix.mul_assoc, Um1, Matrix.mul_one]

variable {L : ℕ} [NeZero L]

/-- Reindex an occupation vector by the HI torus sites. -/
def onSites (L : ℕ) [NeZero L] : ((FHG.tor L).V → Loc) ≃ Fock L :=
  Equiv.arrowCongr (vE L).symm (Equiv.refl Loc)

theorem onSites_apply (u : (FHG.tor L).V → Loc) (x : HI.Site L) :
    onSites L u x = u (vE L x) := rfl

theorem nF_reindex (x : HI.Site L) :
    (nF x).submatrix (onSites L) (onSites L) = (qq (vE L x) : M1 (FHG.tor L)) := by
  ext u v
  rw [submatrix_apply, nF, qq, emb_entry]
  by_cases h : u = v
  · subst v
    rw [diagonal_apply_eq, if_pos (fun _ _ => rfl), diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ ((onSites L).injective.ne h)]
  split
  next h' =>
    rw [diagonal_apply_ne]
    intro hx
    apply h
    funext y
    by_cases hy : y = vE L x
    · rwa [hy]
    · exact h' y hy
  next => rfl

/-- The two copies of the operator from I_Model, with no missing factor of two. -/
theorem nF_basis (b : SBas D) (x : HI.Site L) :
    sit b (FHG.tor L) (two ((nF x).submatrix (onSites L) (onSites L))) =
      diagonal (fun α => (b.q (α (vE L x)) : ℂ)) := by
  rw [nF_reindex, q_matrix]

variable {b : SBas D} {l : Lt (FHG.tor L)}
  {β α : (FHG.tor L).V → b.Λ} {ε : ℝ} {hor : Bool}

/-- The bond orientation agrees, although the two Boolean direction
indices are complements of one another. -/
def linkCurrent (h2 : 2 ≤ L) (b : SBas D) (l : Lt (FHG.tor L))
    (β α : (FHG.tor L).V → b.Λ) (e : Link L) : ℝ :=
  current b l β α (lkB L h2 e)

theorem link_rev (h2 : 2 ≤ L) (b : SBas D) (l : Lt (FHG.tor L))
    (β α : (FHG.tor L).V → b.Λ) :
    linkCurrent h2 b l α β = -linkCurrent h2 b l β α := by
  funext e
  rw [linkCurrent, current_rev]
  rfl

theorem link_mass (h2 : 2 ≤ L) (hD : D.Good) (hl : l.src = 0)
    (hn : sit b (FHG.tor L) (l.mat D ε hor) β α ≠ 0) :
    ∑ e, |linkCurrent h2 b l β α e| ≤ (l.deg : ℝ) / 2 :=
  ((lkB L h2).sum_comp (fun e => |current b l β α e|)).le.trans (current_half_mass hD hl hn)

theorem link_support (h2 : 2 ≤ L) (hD : D.Good) (hl : l.src = 0)
    (hn : sit b (FHG.tor L) (l.mat D ε hor) β α ≠ 0)
    (e : Link L) (he : linkCurrent h2 b l β α e ≠ 0) :
    vE L e.fst ∈ l.X D ∧ vE L e.snd ∈ l.X D := by
  have h := current_support hD hl hn (lkB L h2 e) he
  rwa [lkB_fs, lkB_sn] at h

theorem link_transport (h2 : 2 ≤ L)
    (m : (FHG.tor L).V → ℝ) (j : Bd (FHG.tor L) → ℝ)
    (h : ∀ f : (FHG.tor L).V → ℝ,
      ∑ x, f x * m x = ∑ e, (f (bsn e) - f (bfs e)) * j e) (g : HI.Site L → ℝ) :
    ∑ x, g x * m (vE L x) = ∑ e : Link L, (g e.snd - g e.fst) * j (lkB L h2 e) := by
  have hg := h (fun x => g ((vE L).symm x))
  rw [← (vE L).sum_comp, ← (lkB L h2).sum_comp] at hg
  simpa only [lkB_fs, lkB_sn, Equiv.symm_apply_apply] using hg

/-- The orientation, row and link indexing of HR.H_8b. -/
theorem link_row (h2 : 2 ≤ L) (hD : D.Good) (hl : l.src = 0)
    (hn : sit b (FHG.tor L) (l.mat D ε hor) β α ≠ 0) (g : HI.Site L → ℝ) :
    ∑ x, g x * (b.q (β (vE L x)) - b.q (α (vE L x))) =
      ∑ e : Link L, (g e.snd - g e.fst) * linkCurrent h2 b l β α e :=
  link_transport h2 (fun x => b.q (β x) - b.q (α x)) _ (current_row hD hl hn) g

end FH.C86F

#print axioms FH.C86F.q_matrix
#print axioms FH.C86F.onSites_apply
#print axioms FH.C86F.nF_reindex
#print axioms FH.C86F.nF_basis
#print axioms FH.C86F.link_rev
#print axioms FH.C86F.link_mass
#print axioms FH.C86F.link_support
#print axioms FH.C86F.link_transport
#print axioms FH.C86F.link_row
