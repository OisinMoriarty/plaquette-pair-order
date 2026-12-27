/- Every normalized sequence has a common collection of rectangular pressure bounds. -/
import FH.M22_Bank
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
open FH.T

structure Accounts (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (Z : ℝ) : Prop where
  pos : 0 < Z
  top : Tendsto (fun n => (cs n).D) atTop atTop
  zero : Tendsto (fun n => (cs n).a) atTop (𝓝 0)
  stable : ∀ᶠ n in atTop, Bank rk (cs n) (ws n) Z
  surface : ∀ δ > 0, ∀ᶠ n in atTop, (cs n).D^(2+(cs n).P.σ) ≤ δ*(cs n).T
  energy : ∀ᶠ n in atTop, (cs n).D^2 ≤ (cs n).T

theorem accounts (hx : X.Ok) (hy : FixOk (XF X Cs ps)) (hm : FH.U.MeasOk rk)
    (hp : Moments rk X Cs ps) (hd : 256 ≤ Df0)
    (h : FH.V22.Run rk (XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) :
    ∃ Z, Accounts rk cs ws Z := by
  obtain ⟨A,ha,B,hb,C,hc,x⟩ := hp
  change Tested rk X Cs ps A B C at x
  have s := h.normal.sq.old
  have p := x.season hx hy hm ha hb hc hd h.positive h.normal
  have e (δ) (d : 0 < δ) := (FH.U.ev_rates hy s 1 d).mono (fun _ k => k.2.2.2.1)
  refine ⟨price A B C (allowance (XF X Cs ps)),price_pos ha hb hc ?_,s.top,FH.U.hyp_a s hy,
    p.mono (fun n g => bank g.toMarket (h.normal.small n)),e,?_⟩
  · unfold allowance;linarith [hy.pos.2.2.2.2.2.1]
  · filter_upwards [p,e 1 one_pos] with n g y
    have d : 1 ≤ (cs n).D := by linarith [g.large]
    rw [one_mul] at y
    rw [←Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le d (by linarith [g.sigma] :
      (2:ℝ) ≤ 2+(cs n).P.σ)).trans y

#print axioms accounts
end FH.M22
