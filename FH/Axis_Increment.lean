/-
The padded potential increment. The extra eligible labels are silent,
so every extra potential term vanishes, with no exceptional histories.
-/
import FH.Axis_Ratio
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

def sub {ι κ : Type} (e : ι ↪ κ) {p : ι → Prop} {q : κ → Prop}
    (h : ∀ i, p i ↔ q (e i)) : Subtype p ↪ Subtype q :=
  ⟨fun i => ⟨e i.1,(h i.1).mp i.2⟩,fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))⟩

theorem sub_off {ι κ : Type} (e : ι ↪ κ) {p : ι → Prop} {q : κ → Prop}
    (h : ∀ i, p i ↔ q (e i)) {b : Subtype q}
    (ho : b ∉ Set.range (sub e h)) : b.1 ∉ Set.range e := by
  rintro ⟨i,hi⟩
  exact ho ⟨⟨i,(h i).mpr (hi.symm ▸ b.2)⟩,Subtype.ext hi⟩

def Family.small (f : Family F H) (W : ℕ) :
    {i : F.ι // Elig W (F.lab i)} ↪ {i : H.ι // Elig W (H.lab i)} :=
  sub f.e fun i => (f.pair i).elig W

def Family.large (f : Family F H) (W : ℕ) :
    {i : F.ι // ¬ Elig W (F.lab i)} ↪ {i : H.ι // ¬ Elig W (H.lab i)} :=
  sub f.e fun i => not_congr ((f.pair i).elig W)

def increment (f : Family F H) (m : Mass F) (u : Energy U V)
    (hw : White M) (R : ℝ) (W j : ℕ) :
    Energy (Vpot U F R W j) (Vpot V H R W j) where
  e := f.small W
  sup a := congrArg (fun x => M.B x (4 * R)) (f.pair a.1).shape.2.2
  gen _ := rfl
  val a ω G y := (f.pair a.1).term (m a.1) hw u R y ω G
  tail b hb ω G y := (f.tail b.1 (sub_off f.e
    (fun i => (f.pair i).elig W) hb)).term V R y ω G

theorem residual (f : Family F H) (m : Mass F) (u : Energy U V)
    (hw : White M) (R : ℝ) (W j : ℕ) (Q : M.Cb) (ω : M.Hist)
    (G : ML M) (y : Fld) :
    resF U F R W j Q 0 ω G = resF V H R W j Q y ω G := by
  unfold resF
  rw [(increment f m u hw R W j).on _ _ _ y]
  rfl
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.increment
