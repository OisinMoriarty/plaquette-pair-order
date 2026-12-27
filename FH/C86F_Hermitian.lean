/-
The H.4 z insertion on actual entries. Hermiticity holds on a
mirror-stable family. A single directed summand need not be symmetric.
-/
import FH.C86F_Probe
import FH.C86F_Mirror

open Matrix FH.HI FH.P FH.PA
noncomputable section
namespace FH.C86F
variable {D : Local} {s : FHG.Shape} {b : SBas D} {e : Bd s}

def markedZ (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) (z : Bd s → ℝ) :
    Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ :=
  fun β α => probe (weight₀ b ε hor l β α) (current b l β α) z

def ordinaryZ (b : SBas D) (e : Bd s) (z : Bd s → ℝ) :
    Matrix (s.V → b.Λ) (s.V → b.Λ) ℂ :=
  fun β α => probe (ordinary b e β α) (ordinaryCurrent b e β α) z

theorem markedZ_zero (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) :
    markedZ b ε hor l 0 = weight₀ b ε hor l := by
  ext β α : 1
  exact probe_zero _ _

theorem ordinaryZ_zero (b : SBas D) (e : Bd s) :
    ordinaryZ b e 0 = ordinary b e := by
  ext β α : 1
  exact probe_zero _ _

theorem ordinaryZ_herm (hD : D.Good) (b : SBas D) (ne : bfs e ≠ bsn e) (z : Bd s → ℝ) :
    Herm (ordinaryZ b e z) := by
  unfold Herm
  ext β α : 1
  rw [conjTranspose_apply]
  have h := ordinary_real_symm (b := b) hD ne α β
  have hw : ordinary b e β α = star (ordinary b e α β) :=
    h.2.symm.trans (Complex.conj_eq_iff_im.mpr h.1).symm
  unfold ordinaryZ
  rw [hw, ordinary_rev b e α β, probe_star]

theorem markedZ_adj (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) (z : Bd s → ℝ) :
    (markedZ b ε hor l z)ᴴ = markedZ b ε hor (mirror l) z := by
  ext β α : 1
  rw [conjTranspose_apply]
  unfold markedZ
  rw [mirror_weight, conjTranspose_apply, mirror_current, probe_star]

theorem paired_herm (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) (z : Bd s → ℝ) :
    Herm (markedZ b ε hor l z + markedZ b ε hor (mirror l) z) := by
  rw [Herm, conjTranspose_add, markedZ_adj, markedZ_adj, mirror_twice, add_comm]

/-- A finite family, closed under transposition, without duplicating
fixed points of the involution. -/
theorem family_herm (b : SBas D) (ε : ℝ) (hor : Bool) (S : Finset (Lt s))
    (hS : ∀ l ∈ S, mirror l ∈ S) (z : Bd s → ℝ) :
    Herm (∑ l ∈ S, markedZ b ε hor l z) := by
  rw [Herm, conjTranspose_sum]
  refine Finset.sum_bij (fun l _ => mirror l) hS ?_ ?_ (fun l _ => markedZ_adj b ε hor l z)
  · exact fun _ _ _ _ h => (mirrorEquiv s).injective h
  · exact fun l hl => ⟨mirror l, hS l hl, mirror_twice l⟩

/-- Within a fixed support, any linear cancellation at an entry survives
probing. The coefficients can have either sign or be complex. -/
theorem grouped_probe (b : SBas D) (ε : ℝ) (hor : Bool) (S : Finset (Lt s))
    (r : Lt s) (hS : ∀ l ∈ S, l.X D = r.X D) (a : Lt s → ℂ) (z : Bd s → ℝ)
    (β α : s.V → b.Λ) :
    ∑ l ∈ S, a l * markedZ b ε hor l z β α =
      probe (∑ l ∈ S, a l * weight₀ b ε hor l β α) (current b r β α) z := by
  unfold markedZ probe line
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [current_congr (hS l hl), mul_assoc]

end FH.C86F

#print axioms FH.C86F.markedZ_zero
#print axioms FH.C86F.ordinaryZ_zero
#print axioms FH.C86F.ordinaryZ_herm
#print axioms FH.C86F.markedZ_adj
#print axioms FH.C86F.paired_herm
#print axioms FH.C86F.family_herm
#print axioms FH.C86F.grouped_probe
