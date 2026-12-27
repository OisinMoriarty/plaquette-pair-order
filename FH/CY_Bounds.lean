/-
Record the standard one-rate estimates needed at a common stage. The field remains fixed.
-/
import FH.CY_Law
import FH.CY_Potential
import FH.R6_N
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

def Slots (L : Label M g) (s : L.Smp) := ∀ k, TCl (L.x k) (L.r k) (s k)

def Bounded (L : Label M g) (y : Fld) (θ : L.Θ₀) : Prop :=
  ∀ s, Slots L s → ∀ ω G, ‖L.f ω G θ s y‖ ≤ L.A

structure Basic (D : Domain M) (y : Fld) (L : Label M g) : Prop where
  m : 1 ≤ L.m
  pos : 0 ≤ L.A
  inside : ∀ θ z, z ∈ L.marks θ → M.mcell z ∈ L.S
  balanced : ∀ ω G θ s, L.f ω G θ s y ≠ 0 → D.balanced (L.marks θ)
  norm : ∀ᵐ θ ∂L.π₀, Bounded L y θ
  trial : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∧
      ∀ᵐ q ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)), TCl (L.x i) (L.r i) q

def inner (U : Pot M) (L : Label M g) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n)
    (e : M.Ext) (θ : L.Θ) :=
  ∫ ω, R6.NI U L y q i θ ω ∂M.ker g (q.2 i) (L.marks θ.1) e

def body (U : Pot M) (Q : M.Cb) (y : Fld) (ω : M.Hist) :=
  M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅)

abbrev Eligible (F : Fam M g) (W : ℕ) := {a : F.ι // Elig W (F.lab a)}

structure Active (B R c₀ : ℝ) (y : Fld) (U : Pot M) (L : Label M g) : Prop where
  m : (L.m:ℝ) ≤ B
  ratio : L.A ≤ dA R c₀ L * B
  inner : ∀ {n} (q : Tr M n) (i : Fin n), ∀ᵐ θ ∂L.π, Measurable (R6.NI U L y q i θ)
  outer : ∀ {n} (q : Tr M n) (i : Fin n) (e : M.Ext), AEStronglyMeasurable (CY.inner U L y q i e) L.π
  sum : ∀ (ω : M.Hist) (G : ML M) n, Measurable fun q : Tr M n => ∑ i, GAi U L y q i ω G
  slot : ∀ {n} {q : Tr M n}, TCl L.anchor R q → ∀ i ω G, ¬M.has (M.B L.anchor (4*R)) G →
    ‖GAi U L y q i ω G‖ ≤ L.A * B
  ga : ∀ ω G, ‖GA U L R y ω G‖ ≤ dA R c₀ L

structure Side (D : Domain M) (B R c₀ ε : ℝ) (W j : ℕ) (y : Fld) (U : Pot M) (F : Fam M g) : Prop where
  geom : SInv U F R W
  n : (M.nT g R:ℝ) ≤ B
  trial : ∀ a, IsProbabilityMeasure (M.trLaw a R (M.nT g R)) ∧
    ∀ᵐ q ∂M.trLaw a R (M.nT g R), TCl a R q
  lab : ∀ a, Basic D y (F.lab a)
  active : ∀ a, Elig W (F.lab a) → Active B R c₀ y U (F.lab a)
  sum : Summable (fun a : Eligible F W => (F.lab a.1).A)
  cost : ∑' a : Eligible F W, (F.lab a.1).A ≤ B
  body : ∀ Q, Measurable (CY.body U Q y)
  den : ∀ {a Q}, TC M a R Q → ∀ ω G, ¬M.has (M.B a (4*R)) G →
    M.net Q (M.ext Q ω G) = 0 → M.adm g Q (M.ext Q ω G) → 1 ≤ B * ‖Dint (g:=g) U y Q (M.ext Q ω G)‖
  on : ∀ {a Q}, TC M a R Q → ∀ ω G, ‖U.on (M.cells Q) y ω G‖ ≤ Real.log B
  add : ∀ {a Q}, TC M a R Q → ∀ ω G,
    ‖(Vpot U F R W j).on (M.cells Q) y ω G‖ ≤ Real.log B
  res : ∀ {a Q}, TC M a R Q → ∀ ω G, ‖resF U F R W j Q y ω G‖ ≤ ε

structure Frame (D : Domain M) (g δ B R ε : ℝ) (y : Fld) : Prop where
  large : 3 ≤ B
  R0 : 0 ≤ R
  g0 : 0 ≤ g
  g1 : g ≤ 1
  pay : g ≤ δ
  small : ε ≤ 1
  scale : 1 ≤ B * ε
  stable : Stable D g R
  env : ∀ {a Q}, TC M a R Q → ∀ e A, D.balanced A → (∀ z ∈ A, M.mcell z ∈ M.B a (R/20)) →
    M.net Q e = 0 →
    Integrable (fun ω => ‖M.wi Q y ω‖) (M.ker 1 Q A e) ∧
    ∫ ω, ‖M.wi Q y ω‖ ∂M.ker 1 Q A e ≤ B

#print axioms Side
end FH.CY
