/-
H.8(b), first responses on the actual indices of C.Vpot and C.newFam.
Each mark primitive is carried by true labels. Dummy labels introduce none.
-/
import FH.C86P_Samples

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube
open Classical

variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0} {F : C.Fam M 0}

structure Layers (V E : Type) (U : Pot M) (F : C.Fam M 0) where
  old : Old V E U
  lab : Labels V E F

namespace Layers
variable (S : Layers V E U F) (H : Law M V E) (R : ℝ) (W j : ℕ) (c₀ ε : ℝ)

def extra : Old V E (Vpot U F R W j) where
  val a ω G := gain H S.old (S.lab a.1) R ω G

def extend : Old V E (U.add (Vpot U F R W j)) where
  val := Sum.elim S.old.val (S.extra H R W j).val

def residual (Q : M.Cb) (ω : M.Hist) (G : ML M) : First V E :=
  1 - (-(S.extra H R W j).on (M.cells Q) ω G).exp

def part (p : Particle F W) : Coef V E (p.asLabel U F R W c₀) :=
  match p with
  | .inl a => S.lab a
  | .inr a => {
      val := fun ω G _ _ => -gain H S.old (S.lab a.1) R ω G
      mark := fun _ _ _ _ => 0 }

/-- Kind 1. The scale is fixed under the probes. -/
def group (a : CIx F R W) : Coef V E (cluster U F R W c₀ a) where
  val ω G θ s := First.fixed (a.1.1.factorial : ℝ)⁻¹ *
    ∏ i, (S.part H R W c₀ (a.1.2 i)).val ω G (θ i) (fun k => s ⟨i,k⟩)
  mark ω G θ s :=
    ∑ i, (S.part H R W c₀ (a.1.2 i)).mark ω G (θ i) (fun k => s ⟨i,k⟩)

/-- Kind 3. Relegate the old active flags to the auxiliary sample. -/
def fail (A : Coef V E L) : Coef V E (C.failed R W L) where
  val ω G θ s := A.val ω G θ.1 θ.2 * First.fixed (M.fail 0 (s ()) ω G)
  mark ω G θ _ := A.mark ω G θ.1 θ.2

/-- Kind 4. Earlier trial indicators stay inside each summand. -/
def realResidual (A : Coef V E L) : Coef V E (trueRes U F R W j ε L) where
  val ω G θ s := A.val ω G θ.1 s * ∑ i,
    First.fixed (M.I 0 (θ.2.2 i) ω G * prior θ.2 i ω G) *
      S.residual H R W j (θ.2.2 i) ω G
  mark ω G θ s := A.mark ω G θ.1 s

/-- Kind 5. Retain both admission and the marker exclusion. -/
def dummyResidual (A : Coef V E L) : Coef V E (dumRes U F R W j c₀ ε L) where
  val ω G q _ := exclude L R G
    (-∑ i, trial H S.old A q i ω G * S.residual H R W j (q.2 i) ω G)
  mark _ _ _ _ := 0

/-- The ineligible singleton (kind 2) passes through unchanged. -/
def renew : Labels V E (newFam U F R W j c₀ ε)
  | .inl a => S.group H R W c₀ a
  | .inr (.inl a) => S.lab a.1
  | .inr (.inr (0,a)) => fail R W (S.lab a.1)
  | .inr (.inr (1,a)) => S.realResidual H R W j ε (S.lab a.1)
  | .inr (.inr (2,a)) => S.dummyResidual H R W j c₀ ε (S.lab a.1)

def step : Layers V E (U.add (Vpot U F R W j)) (newFam U F R W j c₀ ε) :=
  ⟨S.extend H R W j, S.renew H R W j c₀ ε⟩

def Agrees : Prop := S.old.Agrees ∧ ∀ i, (S.lab i).Agrees

variable [Fintype V] [Fintype E] (src dst : E → V)

def Good : Prop := S.old.Good src dst ∧ ∀ i, (S.lab i).Valid src dst

/-- Explicit inputs to one step. Trial requirements are only for eligible
labels, almost every list, unexcluded histories and admitted trials. -/
structure Side : Prop where
  prob : ∀ i, IsProbabilityMeasure (F.lab i).π₀
  ready : ∀ i, Elig W (F.lab i) → Ready H S.old (S.lab i) src dst R
  summable : ∀ Q ω G,
    First.SummableAt ((S.extra H R W j).terms (M.cells Q) ω G)

end Layers
end FH.C86P.Cube
