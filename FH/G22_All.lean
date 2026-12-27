import FH.G22_Work
import FH.G22_Functional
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

theorem light (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (hy : FixOk Y) (hm : FH.U.MeasOk rk) (hd : 26 ≤ Df0) : Light rk cs ws := by
  refine ⟨countPrice Y (allowance Y),countPrice_pos hy _,?_⟩
  filter_upwards [FM8.first hy hm hd r.positive r.normal,
    r.normal.sq.old.top.eventually_gt_atTop 0] with m he d p
  refine Paid.of_meas (fun _ _ => by simp only [massBound];exact measurable_const)
    (mul_nonneg (countPrice_pos hy _).le (by positivity)) ?_
  rw [p.eq]
  exact he

theorem current {l : FluxSys} (h : Sharp rk Y cs ws es n U Z q (Cost q ℓ l).toReal)
    (qk : QOk q cq Cq) (p : 0 ≤ N) (x : Trace cs ws l N)
    (s : FHE.SgnOk σ l.tot) (k : ℓ ≠ 0)
    (u : ∀ᶠ v in (U : Filter Trial), 0 ≤ dues Y cs ws v)
    (w : FHE.V16.Honors (limit cs ws U) l σ ℓ (uv U (dues Y cs ws))) :
    ∃ J, FHE.V16.Current q cq Cq N J ∧
      ∀ f, Continuous f → FHE.ip FHE.Q J f = limit cs ws U f :=
  FHE.V16.current qk p x.add x.dual s k
    (h.functional qk (h.limit_dues qk u)) w (sub_add_cancel _ _).le

#print axioms light
#print axioms current
#print axioms Series.work
end FH.G22
