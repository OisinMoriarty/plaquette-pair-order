/-
H.8(a). Extract affine factors from the *actual* starting family.
The field that exposes the matrix entry of every crossed vertex is
allowed in the witness of activity (PB.Spn). A zero at s = 0 alone
is not such a test. This computation never divides by the weight.
-/
import FH.C86Z_Profiles

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐅" => init b ε P hor d J κ

def turn (z : ℂ) : C.Fld := fun i => if i = 3 then z else 0

@[simp] theorem turn_zero : turn 0 = 0 := by ext; simp [turn]

def factor (z : ℂ) (a : 𝐘.V) : ℂ := if a.1.skew then z else 1

omit [NeZero d] in
theorem fy_turn (z : ℂ) (a : 𝐘.V) :
    a.1.fy (turn z) = a.1.fy (turn 1) * factor b ε hor d z a := by
  simp [turn, Lt.fy, factor]

omit [NeZero d] [NeZero J] in
theorem swF_turn (z : ℂ) (θ : 𝐘.Ω) :
    swF b ε P hor d J (turn z) θ = swF b ε P hor d J (turn 1) θ *
      ∏ i, factor b ε hor d z (θ.1.2.1 i) := by
  have hv : turn z 2 = turn 1 2 := by simp [turn]
  unfold swF
  rw [hv, mul_right_comm _ (Complex.exp _), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fy_turn b ε hor d z (θ.1.2.1 i)]
  ring

omit [NeZero J] in
theorem f0_turn (z : ℂ) (Z : Finset (Sl d × Fin J)) (ω : Hs d) (θ : 𝐘.Ω) :
    f0 b ε P hor d J κ Z ω θ (turn z) = f0 b ε P hor d J κ Z ω θ (turn 1) *
      ∏ i, factor b ε hor d z (θ.1.2.1 i) := by
  unfold f0
  rw [swF_turn]
  ring

theorem entry_turn (z : ℂ) (a : 𝐅.ι) (ω G θ s) :
    (𝐅.lab a).f ω G θ s (turn z) = (𝐅.lab a).f ω G θ s (turn 1) *
      ∏ i, factor b ε hor d z (θ.1.1.2.1 i) := by
  change (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 ω.1 θ.1 (turn z) else 0) =
    (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 ω.1 θ.1 (turn 1) else 0) * _
  split
  · exact f0_turn b ε P hor d J κ z _ _ _
  · exact (zero_mul _).symm

theorem prim_nonempty (a : 𝐅.ι) : (𝐅.lab a).S.Nonempty := by
  obtain ⟨x,hx⟩ := a.2.1
  exact ⟨(x,none), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

#print axioms turn_zero
#print axioms fy_turn
#print axioms swF_turn
#print axioms f0_turn
#print axioms entry_turn
#print axioms prim_nonempty
end FH.C86Z.Physical
