/-
A common family for both axes, including empty-weight footprints.
We retain the auxiliary marks (in particular the convention for
simultaneous time-face events) exactly.
-/
import FH.Axis_Scalar
import FH.R6_PmC
open MeasureTheory FH.C FH.AR FH.PA FH.PB FH.HI
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
variable (d J : ℕ) [NeZero d] [NeZero J] (κ g : ℝ)
local notation "𝐘" => Ysy b ε hor d
local notation "𝐙" => Ysy b ε false d
open FH.R6
local notation "𝐁" => F0B b ε P hor d J κ g
local notation "𝐅" => famC (𝐁)
local notation "𝐌" => pmC d J P hor

omit [NeZero d] [NeZero J] in
def FinCost : Prop := ∀ (Z : Finset (Sl d × Fin J)), Z.Nonempty → GZ b ε P hor d J κ Z ≠ ⊤

def carrier (Z : Finset (Sl d × Fin J)) (π : Measure ((𝐙).Ω × Bool))
    (tag : (𝐙).Ω × Bool → Finset (MkB d J)) (f : Hs d → (𝐙).Ω → ℂ) :
    Label (zero (pmC d J P false)) g where
  S := SZr d J Z
  m := Z.card
  Θ₀ := (𝐙).Ω × Bool
  π₀ := π
  marks := tag
  nF := Empty
  x := Empty.elim
  r := Empty.elim
  f ω _ θ _ _ := f ω.1 θ.1
  A := 0

def tag (Z : Finset (Sl d × Fin J)) (θ : (𝐘).Ω × Bool) : Finset (MkB d J) :=
  (mkB b ε hor d J (orient (Y:=(𝐘)) θ)).filter fun z => z.cell ∈ SZr d J Z

omit [NeZero d] in
theorem same_bit (θ : (𝐘).Ω × Bool) :
    orient (Y:=(𝐘)) θ = orient (Y:=(𝐙)) θ := by
  unfold orient NoTicks
  rfl

theorem stamp (Z : Finset (Sl d × Fin J)) (θ : (𝐘).Ω × Bool) :
    tag b ε false d J Z θ = tag b ε hor d J Z θ := by
  unfold tag
  rw [same_marks b ε hor d J (orient (Y:=(𝐘)) θ),same_bit b ε hor d θ]

theorem tags (Z : Finset (Sl d × Fin J)) : tag b ε false d J Z = tag b ε hor d J Z :=
  funext (stamp b ε hor d J Z)

def pureValue (Z : Finset (Sl d × Fin J)) (ω : Hs d) (θ : (𝐙).Ω) : ℂ :=
  if cfg b ε false d J Z θ then value b ε P false d J κ Z ω θ else 0

def common : Fam (zero (pmC d J P false)) g where
  ι := {Z : Finset (Sl d × Fin J) // Z.Nonempty ∧ FH.A.Hist.CConn (cadj (nbS d) J true) Z}
  lab Z := carrier b ε P d J g Z.1
    ((cropped b ε P false d J κ Z.1).prod ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)))
    (tag b ε false d J Z.1) (pureValue b ε P d J κ Z.1)

local notation "𝐇" => common b ε P d J κ g

def forget : (𝐅).ι ↪ (𝐇).ι where
  toFun Z := ⟨Z.1,Z.2.1,Z.2.2.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : (𝐇).ι => x.1) h)

theorem common_mass (h : FinCost b ε P false d J κ) : Mass (𝐇) := by
  intro Z
  haveI := finite b ε P false d J κ Z.1 (h Z.1 Z.2.1)
  haveI : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (by norm_num))
  exact ⟨inferInstanceAs (IsFiniteMeasure ((cropped b ε P false d J κ Z.1).prod
    ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)))),fun i => Empty.elim i⟩

theorem f0_mass : Mass (𝐅) := by
  intro Z
  haveI := F0B_prob b ε P hor d J κ g Z
  exact ⟨inferInstanceAs (IsFiniteMeasure ((𝐁).lab Z).π₀),fun i => Empty.elim i⟩

theorem mute (Z : (𝐁).ι) :
    Mute ((𝐅).lab Z) (Clear b ε hor d ×ˢ Set.univ) := by
  intro θ ht ω G s
  have hθ : θ.1 ∉ Clear b ε hor d := fun h => ht ⟨h,Set.mem_univ _⟩
  change (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 0 else 0) = 0
  rw [cost,missing b ε P hor d J κ Z.1 ω.1 θ.1 hθ,mul_zero,ite_self]

end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.common_mass
#print axioms FH.RiskH.Axis.mute
