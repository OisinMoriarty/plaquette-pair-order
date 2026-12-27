/-
  Exact one-cell estimate used by Operation B, D.17 and D.20.
  An explicit raw decomposition is one sufficient route. The direct
  dyadic induction in SH_RDirect supplies the same conclusion.
-/
import FH.SH_Raw
noncomputable section
namespace FH.QG.SH
open FH FH.DR FH.X

def RawBound (E : State → Prop) (O : Params → Box → Record → Prop)
    (P₀ : Params) (c : DConst) (Pal : Palette) (cH C₁ Cρ : ℝ) : Prop :=
    ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ K' L₀ : ℝ, 0 ≤ K' ∧ ∀ (S : State) (L : ℝ), 0 ≤ L →
    MOk P₀ c S → E S →
    ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ)
      (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → P5At c Pal L S W.s → Near c W →
      rs ≤ W.s → ext.ok W lamW → I.Nonempty →
      (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      O S.P Q lam → RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
      CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
      SlotsC Pal S.P Csep rs ζ₀ Q lam W lamW I →
      (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ min cH (c.hstar / (2 * max c.Cra 1)) →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - L * (|C₁| + |Cρ|) * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I +
          W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) +
          (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW)

theorem RawBound.of_D8atO {E : State → Prop} {O : Params → Box → Record → Prop}
    {P₀ : Params} {c : DConst} {Pal : Palette} {cH C₁ Cρ : ℝ}
    (hcH : 0 < cH) (h8 : D8atO E O P₀ c Pal cH C₁ Cρ) :
    RawBound E O P₀ c Pal cH C₁ Cρ := raw_cellO hcH h8

#print axioms RawBound.of_D8atO
end FH.QG.SH
