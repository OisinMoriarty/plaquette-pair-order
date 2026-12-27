/-
FH.W13L_Allow. Transport scalar label validity to larger, explicit jet allowances.
(Copy of FH.W13_Allow for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Compat
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M 0} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ
  correctionJ newPotJ resJ earlier)
open FH.B86A (liftA)
variable {W : InnerJ α M} {P : PotJ α U} {H : LabelJ α L} {F : Fam M 0}

/-- An allowance statement about the lifted coefficient. Failures are paid
on their own trial record, with the exterior read from the history. -/
def Bound (κ A : ℝ) (H : LabelJ α L) : Prop :=
  0 ≤ A ∧ ∀ᵐ θ ∂L.π₀, ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) →
    ∀ ω G, (H.val ω G θ s).nm ≤
      A * Real.exp (-((κ-1/2)*M.kE (L.marks θ))) * L.ind ω G s

def Legal (ok : Finset M.Cell → ML M → Prop) (H : LabelJ α L) : Prop :=
  ∀ ω G θ s, H.val ω G θ s ≠ 0 →
    ok L.S (L.marks θ) ∧ MSep M (L.marks θ) L.x L.r

theorem Bound.mono {κ A B : ℝ} (h : Bound κ A H) (hab : A ≤ B) : Bound κ B H :=
  ⟨h.1.trans hab,h.2.mono fun _ hθ s hs ω G =>
    (hθ s hs ω G).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le) (FH.R6.ind01 L ω G s).1)⟩

theorem allowance_ok {δ κ s : ℝ} (h : Ok5 mG agree κ δ L) (hs : 0 ≤ s) :
    Ok5 mG agree κ δ (liftA s L) := by
  have h' : L.A ≤ (liftA s L).A :=
    le_mul_of_one_le_right h.A0 (Real.one_le_exp (by positivity))
  obtain ⟨gd,hg,hm,hb⟩ := h.gd
  refine ⟨h.conn,h.m1,h.prob,h.inside,h.res,h.dis,h.A0.trans h',h.tri,
    ⟨gd,hg,hm,?_⟩,h.mm⟩
  intro θ hθ t ht
  obtain ⟨h1,h2,h3⟩ := hb θ hθ t ht
  refine ⟨h1,fun ω G y hy => ?_,h3⟩
  exact (h2 ω G y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le) (FH.R6.ind01 L ω G t).1)

theorem allowance_el {s : ℝ} (h : FH.R6.CN.El mG ok agree c R₀ j L) (hs : 0 ≤ s) :
    FH.R6.CN.El mG ok agree c R₀ j (liftA s L) := ⟨allowance_ok h.o hs,h.S,h.r,h.k⟩

theorem marked_legal (h : Legal ok H) {θ : L.Θ₀}
    (hn : ∃ t ω, markedJ W P H q i (θ,t) ω ≠ 0) :
    ok L.S (L.marks θ) ∧ MSep M (L.marks θ) L.x L.r := by
  obtain ⟨t,ω,hh⟩ := hn
  apply h ω (L.marks θ) θ t
  intro hz
  simp [markedJ,hz] at hh

#print axioms allowance_el
#print axioms marked_legal
end FH.W13.L
