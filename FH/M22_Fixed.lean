/- At any fixed number of boxes only the total volume matters asymptotically. -/
import FH.M22_Entropy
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

structure Group (c : Case) (t : ℝ) (I : Finset ι) (f : ι → Box) : Prop where
  sep : (I:Set ι).PairwiseDisjoint (fun i => region (f i))
  box : ∀ i ∈ I, Small (f i) c.D
  vol : t^2 * (∑ i ∈ I, (f i).vol) ≤ 64*c.D^3

theorem fixed (a : Accounts rk cs ws Z) (e : 0 < t) (L : ℝ) :
    ∀ᶠ n in atTop, ∀ (ι : Type) (I : Finset ι) (f : ι → Box), (I.card:ℝ) ≤ L →
      Group (cs n) t I f → Frame (cs n) 1 1 (cs n).D t I f := by
  have p := a.zero.mul_const t
  rw [zero_mul] at p
  let l := max L 1
  have he : 0 < l := lt_max_of_lt_right one_pos
  filter_upwards [p.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    a.top.eventually_ge_atTop L,a.top.eventually_ge_atTop 1,a.energy,
    a.surface 1 one_pos,a.surface l⁻¹ (by positivity)] with n v g d r y z ι I f h w
  rw [inv_mul_eq_div,le_div_iff₀ he] at z
  have nn := (zero_le_one.trans d)
  refine ⟨one_mul _,d,le_rfl,le_rfl,?_,?_,?_,w.sep,w.box,?_,e,v⟩
  · rw [one_mul];exact h.trans (g.trans ((le_self_pow₀ d (by decide : (2:ℕ) ≠ 0)).trans r))
  · rwa [mul_one]
  · rw [one_mul,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (by positivity)).trans z
  · simpa only [mul_one] using w.vol

#print axioms fixed
end FH.M22
