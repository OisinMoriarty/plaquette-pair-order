import FH.G22_Terminal
import FH.G22_Layer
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

theorem panel.large (h : panel Q j) (i : Ix) : M22.Small (blocks Q j i) Q.s :=
  h.small (by
    have b := h.volume.1
    linarith [div_le_self b.le (show 1 ≤ (2:ℝ)^j by
      exact one_le_pow₀ (by norm_num))]) i

theorem panel.whole (h : panel Q j) (e : Q.s = c.D) :
    M22.Group c 1 (boardN j) (blocks Q j) := by
  refine ⟨h.cut.sep,?_,?_⟩
  · rw [←e]; exact fun i _ => h.large i
  · rw [←e,one_pow,one_mul]
    exact (total_vol h.cut.sep h.cut.sub).trans h.volume.2

theorem panel.strip (h : panel Q j) (e : Q.s = c.D) :
    M22.Group c (Real.sqrt (2^j)) (rim j) (blocks Q j) := by
  refine ⟨(fun _ hi _ hp => h.cut.sep (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hp).1),?_,?_⟩
  · rw [←e]; exact fun i _ => h.large i
  · rw [←e,Real.sq_sqrt (by positivity)]
    exact h.thin

theorem single (h : Selected rk cs ws es n U) (a : Accounts rk cs ws Z)
    (I : Finset ι) (f : ℕ → ι → Box) (e : 0 < t) :
    ∀ᶠ v in (U : Filter Trial), M22.Group (cs v.1) t I (f v.1) →
      ∀ o : Fin 3, amount (watch (cs v.1) (ws v.1)) o I (f v.1) v.2 ≤
        Z*(1/t)*stock (cs v.1) := by
  simp only [imp_forall_iff]
  rw [eventually_all]
  intro o
  have p : ∀ᶠ m in atTop, ((({()} : Finset _root_.Unit).card):ℝ) ≤ Real.exp (0*(cs m).D) := by simp
  filter_upwards [M22.uniform h a (fun _ => {()}) (fun _ _ => I) (fun m _ => f m) p e I.card o]
    with v g
  exact g () (Finset.mem_singleton_self _) le_rfl

#print axioms panel.strip
#print axioms single
end FH.G22
