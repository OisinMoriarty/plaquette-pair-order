import FH.S22_Mask
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}

theorem mask_jm (h : FH.U.MeasOk rk) (c : Case) (w : Wit) (ξ η A ε : ℝ) (n : ℕ) :
    JM (masked rk c w ξ η A ε n) := by
  intro Q lam G k ev ph x
  exact Measurable.ite (measurable_fst (guard_meas c w ξ η A ε k ev))
    (Measurable.ite ((measurableSet_le measurable_const (h.tr c 1 Q lam G k ev ph x)).inter
      (measurableSet_lt (h.tr c (V22.width n) Q lam G k ev ph x) measurable_const))
      measurable_const measurable_const) measurable_const

theorem Guard.pass (h : Guard c w ξ η A ε fl) (hd : 0 < d) (hb : 0 < b)
    (o : Fin 3) (a : ℕ) (S : Finset Pos) (t y : ℝ) (ht : 0 < t)
    (g : ∀ f J, R22.Complete c w f J ε → Decay J ξ η A →
      t * (∑ p ∈ S, (bulk (watch c w) o d a b f p / unit c)^2) ≤ y) :
    t * (∑ p ∈ S, (bulk (watch c w) o d a b fl p / unit c)^2) ≤ y := by
  cases d with
  | zero => contradiction
  | succ d =>
    cases b with
    | zero => contradiction
    | succ b =>
      rw [mul_comm,←le_div_iff₀ ht]
      refine h (o,d,a,b,S) (y/t) fun f J k e => (le_div_iff₀ ht).mpr ?_
      rw [mul_comm]
      exact g f J k e

#print axioms mask_jm
#print axioms Guard.pass
end FH.S22
