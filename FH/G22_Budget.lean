import FH.G22_Bounds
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

structure Budget (c : Case) (w : Wit) (fl : FreeList) (j : ℕ) (Z : ℝ) : Prop where
  dim : w.Q.s = c.D
  grid : panel w.Q j
  full : ∀ o, amount (watch c w) o (boardN j) (blocks w.Q j) fl ≤ Z*stock c
  outer : ∀ o, amount (watch c w) o (rim j) (blocks w.Q j) fl ≤ Z*(1/Real.sqrt (2^j))*stock c

structure Series (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag)
    (n : ℕ) (U : Ultrafilter Trial) (Z : ℝ) : Prop where
  selected : Selected rk cs ws es n U
  data : Accounts rk cs ws Z
  cube : ∀ m, (ws m).Q.IsCube ∧ (ws m).Q.s = (cs m).D

theorem Series.budget (h : Series rk cs ws es n U Z) (j : ℕ) :
    ∀ᶠ v in (U : Filter Trial), Budget (cs v.1) (ws v.1) v.2 j Z := by
  let f := fun m => blocks (ws m).Q j
  filter_upwards [single h.selected h.data (boardN j) f one_pos,
    single h.selected h.data (rim j) f (by positivity : 0 < Real.sqrt (2^j)),
    h.selected.top.eventually (h.data.top.eventually_ge_atTop (1024*((2:ℝ)^j)^2))] with v a b d
  obtain ⟨g,e⟩ := h.cube v.1
  have u : panel (ws v.1).Q j := at_place g (by rw [e];exact d)
  refine ⟨e,u,?_,b (u.strip e)⟩
  simpa only [div_one,mul_one] using a (u.whole e)

theorem Budget.pos (h : Budget c w fl j Z) : 0 < c.D := h.grid.volume.1.trans_eq h.dim
theorem Budget.positive (h : Budget c w fl j Z) : 0 < stock c :=
  mul_pos (amp_pos _ _ h.pos) (pow_pos h.pos _)

#print axioms Series.budget
end FH.G22
