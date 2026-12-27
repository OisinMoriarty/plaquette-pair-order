/-
A countable sum can be reindexed into a larger family when all
unmatched terms vanish. This applies to every fixed fibre of supports.
-/
import FH.Axis_Base
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

theorem padded {ι κ α : Type} [AddCommMonoid α] [TopologicalSpace α]
    (e : ι ↪ κ) (f : ι → α) (h : κ → α)
    (v : ∀ i, f i = h (e i)) (z : ∀ b, b ∉ Set.range e → h b = 0) :
    ∑' i, f i = ∑' b, h b := by
  refine (tsum_congr v).trans (e.injective.tsum_eq ?_)
  intro b hb
  exact Classical.byContradiction fun hn => hb (z b hn)

theorem Energy.on (u : Energy U V) (X : Finset M.Cell) (ω : M.Hist)
    (G : ML M) (y : Fld) : U.on X 0 ω G = V.on X y ω G := by
  unfold Pot.on
  refine padded u.e _ _ ?_ ?_
  · intro i
    rw [u.sup,u.val _ _ _ y]
  · intro b hb
    rw [u.tail b hb]
    simp

theorem Energy.tot (u : Energy U V) (ω : M.Hist)
    (G : ML M) (y : Fld) : U.tot 0 ω G = V.tot y ω G :=
  padded u.e _ _ (fun i => u.val i ω G y) (fun b hb => u.tail b hb ω G y)

theorem Energy.slice (u : Energy U V) (T : Finset M.Cell → Prop)
    (ω : M.Hist) (G : ML M) (y : Fld) :
    (∑' i, if T (U.sup i) then (U.val i ω G 0).re else 0) =
      ∑' b, if T (V.sup b) then (V.val b ω G y).re else 0 := by
  refine padded u.e _ _ ?_ ?_
  · intro i
    rw [u.sup,u.val _ _ _ y]
  · intro b hb
    simp [u.tail b hb]

def empty (M : PM) : Energy (Pot.zero M) (Pot.zero (zero M)) where
  e := Function.Embedding.refl Empty
  sup i := i.elim
  gen i := i.elim
  val i := i.elim
  tail i := i.elim

def Energy.add {T : Pot M} {Y : Pot (zero M)} (u : Energy U V) (v : Energy T Y) :
    Energy (U.add T) (V.add Y) where
  e := Function.Embedding.sumMap u.e v.e
  sup i := by rcases i with i|i; exact u.sup i; exact v.sup i
  gen i := by rcases i with i|i; exact u.gen i; exact v.gen i
  val i := by rcases i with i|i; exact u.val i; exact v.val i
  tail b hb := by
    rcases b with b|b
    · refine u.tail b ?_
      rintro ⟨i,rfl⟩
      exact hb ⟨.inl i,rfl⟩
    · refine v.tail b ?_
      rintro ⟨i,rfl⟩
      exact hb ⟨.inr i,rfl⟩
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Energy.on
#print axioms FH.RiskH.Axis.Energy.slice
#print axioms FH.RiskH.Axis.Energy.add
