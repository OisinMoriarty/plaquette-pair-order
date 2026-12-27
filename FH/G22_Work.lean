import FH.G22_Slow
import FH.G22_Depth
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

def Approx (cs : ℕ → Case) (ws : ℕ → Wit) (U : Ultrafilter Trial)
    (b : Vec → Vec) (W : Trial → ℝ) :=
  ∃ M > 0, ∀ᶠ v in (U : Filter Trial), ∀ k, reach (cs v.1) k →
    |W v - form (watch (cs v.1) (ws v.1)) v.2 (boardN k)
      (blocks (ws v.1).Q k) (b ∘ corner k)| ≤
      M * (Mass cs ws v + (cs v.1).D^3) / 2^k

theorem Series.work (h : Series rk cs ws es n U Z)
    (s : ∀ m, 0 ≤ (cs m).P.σ) (l : Light rk cs ws)
    {b : Vec → Vec} {W : Trial → ℝ} (g : Nice b K) (r : Approx cs ws U b W) :
    Tendsto (fun v => W v / M22.stock (cs v.1)) (U : Filter Trial)
      (𝓝 (limit cs ws U b)) := by
  obtain ⟨M,m,a⟩ := r
  rw [Metric.tendsto_nhds]
  intro ε d
  obtain ⟨j,q⟩ := h.remote g (by positivity : 0 < ε/3)
  filter_upwards [a,q,h.slow s l j (by positivity : 0 < ε/3/M),
    h.selected.top.eventually (h.data.top.eventually_gt_atTop 0)] with v t y ⟨k,hk,u,p⟩ e
  have ea : 0 < (cs v.1).a := amp_pos _ _ e
  have ep : 0 < M22.stock (cs v.1) := mul_pos ea (pow_pos e _)
  have z : |W v / M22.stock (cs v.1) - evalAt cs ws b k v| ≤ ε/3 := by
    rw [evalAt,test,val,←sub_div,abs_div,abs_of_pos ep,div_le_iff₀ ep]
    refine (t k u).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left p m.le).trans_eq
      (by rw [←mul_assoc,←mul_assoc,mul_div_cancel₀ _ m.ne',M22.stock];ring)
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt
    ((add_le_add z (y k hk u)).trans_lt (by linarith))

#print axioms Series.work
end FH.G22
