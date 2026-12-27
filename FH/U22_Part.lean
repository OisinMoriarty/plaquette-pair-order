import FH.U22_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}

def levelFee (R : Patch) (A B σ M u : ℝ) (k : ℕ) :=
  (36*R.r*A + 3*R.r^2*u*M)*2^k + 36*R.r*B*((2:ℝ)^k)^σ

theorem part (h : Data μ S F R.r δ A B σ) (p : Variation μ f M)
    (a : 0 < u) (b : u ≤ 1) (hk : k ∈ R.stages) (v : Depth) :
    Bill μ S (dual u) (R.part F f v k) (R.r/8*2^k) (levelFee R A B σ M u k) := by
  have z : R.Scales μ S F f (dual u) k (R.r*(2^k)^2/144)
      (costAt R A B σ k) (u*M) v := ⟨scale h p a b hk _,scale h p a b hk _⟩
  refine (R.part_bill z).bound (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
    ring
  unfold levelFee costAt Patch.rate
  rw [Real.rpow_sub_one (by positivity : (2:ℝ)^k ≠ 0)]
  field_simp
  ring

theorem geom (R : Patch) :
    ∑ k ∈ R.stages, (2:ℝ)^k ≤ 2*(2:ℝ)^R.m := by
  have h (m : ℕ) : (∑ k ∈ Finset.range (m+1), (2:ℝ)^k)+1 = 2*2^m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ,pow_succ];linarith
  unfold Patch.stages
  linarith only [h R.m]

#print axioms part
#print axioms geom
end FH.U22
