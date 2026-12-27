/-
TT: copy of FH.CY_HDiscrete with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
A bijection of contributing discrete labels on every fixed clock chamber.
-/
import FH.TT_HMeas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

variable {Z : Finset (Sl d × Fin J)} {i : Fin J} {t : ℝ} {P : Params} {κ g : ℝ}

open FH.CN

abbrev Labels (b : SBas D) (ε : ℝ) (hor : Bool) (d n : ℕ) :=
  (Fin n → (Ysy b ε hor d).V) × (Sl d → Option b.Λ)

def enter (z : Labels b ε hor d n) (u : Fin n → ℝ) : (Ysy b ε hor d).Ω :=
  packet z.1 z.2 u

theorem enter_inj (u : Fin n → ℝ) :
    Function.Injective (fun z : Labels b ε hor d n => enter z u) := by
  intro z z' he
  have h := congrArg Sigma.fst he
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem Orbit.forward (h : Orbit a c ω ν) (hD : D.Good) (hz : foot 1 J ω = Z) :
    ν ∈ retained b ε hor d J (a.image c Z) :=
  ⟨h.valid hD,(h.footprint hD).trans (congrArg _ hz),h.periodic⟩

theorem label_forward (a : Board d) (hs : Slice c j u) (z : Labels b ε hor d n)
    (hz : Valid true (enter z u)) :
    ∃ z' : Labels b ε hor d n, Orbit a c (enter z u) (enter z' (spin c j u)) := by
  refine ⟨⟨a.letters j z.1,relocate a.site (stk z.1 z.2 j)⟩,hz,hs.good,?_⟩
  exact hs.transport a _ _

theorem label_match (hD : D.Good) (a : Board d) (hs : Slice c j u) :
    BRel (fun z z' : Labels b ε hor d n =>
      Orbit a c (enter z u) (enter z' (spin c j u)))
      (fun z => Valid true (enter z u)) (fun z => Valid true (enter z (spin c j u))) := by
  refine ⟨label_forward a hs,?_,?_,?_⟩
  · intro z' hz'
    obtain ⟨z,h⟩ := label_forward a.rev hs.spin z' hz'
    have hh := h.rev hD
    rw [Board.rev_rev,other_other,spin_back] at hh
    exact ⟨z,hh⟩
  · intro x y z hy hz
    exact enter_inj (spin c j u) (hy.eq.symm.trans hz.eq)
  intro x y z hx hy
  exact enter_inj u ((hx.rev hD).eq.symm.trans (hy.rev hD).eq)

theorem label_sum (hD : D.Good) (a : Board d) (hs : Slice c j u)
    {F G : (Ysy b ε hor d).Ω → ℝ≥0∞}
    (hf : ∀ ω, F ω ≠ 0 → Valid true ω) (hg : ∀ ν, G ν ≠ 0 → Valid true ν)
    (he : ∀ ω ν, Orbit a c ω ν → F ω = G ν) :
    (∑' z : Labels b ε hor d n, F (enter z u)) =
      ∑' z, G (enter z (spin c j u)) :=
  (label_match hD a hs).tsum (fun _ => hf _) (fun _ => hg _) (fun _ _ => he _ _)

#print axioms label_sum
end FH.CY.GT
