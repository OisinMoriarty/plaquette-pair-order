import FH.CT_Markers
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


def hit (η : Hs d) (x : Pl d) (t : ℝ) : Prop :=
  ∃ i, η.2 i = t ∧ isMk (η.1.2.2 i) = false ∧ (tu (η.1.2.2 i) x).isSome = true

def Probe (a : Gate d J e K) (S : Finset (RC d J)) (η : Hs d) (η' : Hs e) : Prop :=
  ∀ x t, 0 < t → t < (J:ℝ) → cellR (x,t) ∈ S →
  x ∈ a.xy.fr.X → tj J ⌊t⌋ ∈ a.clk.X →
  vl η x t = vl η' (a.xy.fr.u x) (t+a.k) ∧
    (hit η x t → hit η' (a.xy.fr.u x) (t+a.k))

namespace Room

lemma veto_le (h : a.Room b ε hor ω) (hZ : foot 1 J ω ⊆ Z) {η : Hs d} {η' : Hs e}
    (u : a.Probe (SZr d J Z) η η') (v : veto b ε hor e K η' (a.move b ε hor ω)) :
    veto b ε hor d J η ω := by
  constructor
  · intro i x hm ht
    by_contra hw
    obtain ⟨p,q,hx,hj⟩ := h.live hw
    obtain ⟨i',eq,hm',ht'⟩ := (u x _ p q (cell_of b ε hor hZ p.le q hw) hx hj).2 ⟨i,rfl,hm,ht⟩
    have z := v.1 i' _ hm' ht'
    rw [eq,h.stt_on _ hx] at z
    exact hw z
  · intro x t p q hw
    obtain ⟨_,_,hx,hj⟩ := h.live hw
    obtain ⟨p',q',_⟩ := slide p.le q hj
    rw [(u x t p q (cell_of b ε hor hZ p.le q hw) hx hj).1]
    exact v.2 _ _ p' q' (by rw [h.stt_on _ hx]; exact hw)

lemma veto_iff (h : a.Room b ε hor ω) (hZ : foot 1 J ω = Z) {η : Hs d} {η' : Hs e}
    (u : a.Probe (SZr d J Z) η η') (u' : a.rev.Probe (SZr e K (Z.image a.nodes.u)) η' η) :
    veto b ε hor d J η ω ↔ veto b ε hor e K η' (a.move b ε hor ω) := by
  refine ⟨fun v => h.moved.veto_le (by rw [h.foot_image,hZ]) u' ?_,h.veto_le (by rw [hZ]) u⟩
  rw [h.round_trip]; exact v

end Room
end Gate

#print axioms Gate.Room.veto_iff
end FH.CT
