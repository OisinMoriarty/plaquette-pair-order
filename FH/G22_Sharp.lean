import FH.G22_Debt
import FH.G22_System
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

structure Sharp (rk : RankRule) (Y : Fixd) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag)
    (n : ℕ) (U : Ultrafilter Trial) (Z : ℝ) (q : Vec → ℝ) (B : ℝ) : Prop
    extends Series rk cs ws es n U Z where
  obey : Obeys rk Y cs ws q B
  amp : ∀ m, (cs m).a = primary (cs m)
  tiny : ∀ δ > 0, ∀ᶠ m in atTop, ∀ i o, |shift (cs m) (ws m) i o| ≤ δ

theorem sharp (h : Selected rk cs ws es n U) (a : Accounts rk cs ws Z)
    (s : Obeys rk (FH.T.XF X Cs ps) cs ws q B)
    (u : X.Ok) (hy : FixOk (FH.T.XF X Cs ps)) (v : V22.Regular cs)
    (r : V22.Run rk (FH.T.XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) :
    Sharp rk (FH.T.XF X Cs ps) cs ws es n U Z q B := by
  have p := r.normal.sq.old
  refine ⟨⟨h,a,fun m => (r.fails m).cube⟩,s,fun m =>
    (v.broad m).amplitude u (p.pri m).same (p.rate m) (v.large m),?_⟩
  intro δ d
  filter_upwards [FH.U.ev_rates hy p 1 d] with m x i o
  have e := one_pos.trans (v.large m)
  have t : 0 < (cs m).a := amp_pos _ _ e
  rw [shift,abs_div,abs_of_pos t,div_le_iff₀ t]
  have b := (r.fails m).fld.trans (min_le_right _ _)
  exact ((BR.abs_le_n3 _ _).trans b).trans (mul_le_mul_of_nonneg_right x.2.1 t.le)

#print axioms sharp
end FH.G22
