import FH.U22_Remainder
import FH.P12_Rate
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

theorem candidate (hw : R12.Fits W₀ V T) (hv : R12.Wide V) (hp : R12.Protected w.Q V)
    (hl : μ.live fl) (hc : R12.Clear V w.G fl) (h : Honest μ (watch c w))
    (hd : 4 ≤ D) (hh : D+4 ≤ n) (hr : R12.CapReach rk V w.G D)
    (hi : Margin w.Q S W₀.dir (2^R.m) R.a R.b)
    (ha : W₀.index V ∈ S) (hs : R12.Uses R W₀ r) :
    |Fc rk c.P (w.h fl) V T| ≤ |S22.center c w fl W₀ (2^R.m) V| +
      error R (watch c w) W₀.dir n fl (W₀.index V) := by
  have e := decomp h hi hl ha
  have g := hi
  rw [hs.a,hs.b] at g
  have f := R12.candidate_abs hw hv hp hl hc h hd hh hr g (Nat.two_pow_pos _) ha hs.sized
  have t := (le_abs_self _).trans (f.trans (le_abs_self _))
  unfold Patch.raw at e
  unfold S22.center error
  rw [hs.a,hs.b] at e ⊢
  linarith only [e,t]

theorem missed (z : 0 < c.D) (t : 0 < τ) (n : ℕ)
    (h : |Fc rk c.P (w.h fl) V T| ≤ |S22.center c w fl W₀ n V| + r) :
    miss rk c w W₀ n τ T fl V ≤ er ((τ*unit c)⁻¹*r) := by
  unfold miss
  split
  · exact zero_le _
  apply ENNReal.one_le_ofReal.mpr
  rw [←div_eq_inv_mul,one_le_div (mul_pos t (unit_pos z))]
  linarith

#print axioms candidate
end FH.U22
