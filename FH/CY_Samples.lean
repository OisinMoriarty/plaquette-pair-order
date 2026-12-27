/-
Transport all auxiliary coordinates, including active flags, with almost-sure coefficient bounds.
-/
import FH.CY_Slot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable {u : Pass D g δ B R c₀ ε W j y U V F F'}
  {θ : L.Θ} {θ' : L'.Θ}

theorem Flags.slots {e : L.nF ≃ L'.nF} {s : L.Smp} {s' : L'.Smp}
    (k : Flags (L:=L) (L':=L') e s s') : Slots L s := by
  intro i
  obtain ⟨l,rfl⟩ := e.symm.surjective i
  exact (k l).2.2

def Compared (D : Domain M) (δ : ℝ) (y : Fld) (L : Label M g) (L' : Label M 0)
    (θ : L.Θ) (θ' : L'.Θ) : Prop :=
  L.marks θ.1 = L'.marks θ'.1 ∧
  (∀ ω G, ‖L.f ω G θ.1 θ.2 y‖ ≤ L.A) ∧
  ∀ ω G, D.good L.S ω G → Only (M:=M) L.S G (L.marks θ.1) →
    ‖L.f ω G θ.1 θ.2 y - L'.f ω G θ'.1 θ'.2 y‖ ≤ L.A * (L.m * δ)

theorem Pair.samples (h : Pair D δ y true L L') (l : Basic D y L) :
    TrC L.π L'.π (Compared D δ y L L') := by
  obtain ⟨r,e,t,k,p⟩ := h.law
  have u := law_trim t l.norm (ae_of_all _ fun _ => trivial)
  refine (u.prod (flag_law k l.trial)).mono fun θ θ' h => ?_
  obtain ⟨b,f⟩ := p θ.1 θ'.1 h.1.1
  exact ⟨b,h.1.2.1 θ.2 (Flags.slots (L:=L) (L':=L') h.2),
    fun ω G e g => f _ _ h.2 ω G e fun _ => g⟩

theorem AtLabel.deeps (r : AtLabel u L L') (θ : L.Θ) :
    Deep L.anchor R (L.marks θ.1) := fun _ hz => r.small (r.left.inside _ _ hz)

theorem AtLabel.multiplier (r : AtLabel u L L') (h : Compared D δ y L L' θ θ')
    (t : TCl L.anchor R q) (b : D.balanced (L.marks θ.1))
    (p : D.good (M.B L.anchor (4*R)) ω (L.marks θ.1)) (i : Fin n) :
    ‖L.f ω (L.marks θ.1) θ.1 θ.2 y * before g q i ω (L.marks θ.1) -
      L'.f ω (L.marks θ.1) θ'.1 θ'.2 y * before 0 q i ω (L.marks θ.1)‖ ≤ L.A * fee B δ 1 := by
  have c := u.frame
  have d := r.deeps θ
  rw [c.before t p (d.only u.side.geom.mono c.R0) d b i,←sub_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (before_norm _ _ _ _ _)).trans ?_
  refine (h.2.2 _ _ (D.sub (u.in4 r) p) (Only.self (r.left.inside _))).trans ?_
  rw [fee_succ _ _ 0,fee_zero,mul_comm δ B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r.act.m c.d0) r.left.pos

#print axioms AtLabel.multiplier
end FH.CY
