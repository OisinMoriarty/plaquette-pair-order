import FH.G22_Reach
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

def Mass (cs : ℕ → Case) (ws : ℕ → Wit) (v : Trial) :=
  massBound (watch (cs v.1) (ws v.1)) v.2

def Light (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) :=
  ∃ M > 0, ∀ᶠ m in atTop, ∀ p : Sample rk (cs m) (ws m),
    Paid p.mean (massBound (watch (cs m) (ws m))) (M*(cs m).D^3)

theorem Series.slow (h : Series rk cs ws es n U Z) (s : ∀ m, 0 ≤ (cs m).P.σ)
    (l : Light rk cs ws) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ v in (U : Filter Trial), ∃ k ≥ j, reach (cs v.1) k ∧
      Mass cs ws v + (cs v.1).D^3 ≤ ε*((cs v.1).a*2^k)*(cs v.1).D^3 := by
  obtain ⟨M,p,m⟩ := l
  refine h.selected.accept ?_
  intro δ hd
  filter_upwards [can_reach h.data s j (by positivity : 0 < (M/δ+1)/ε),
    h.data.top.eventually_gt_atTop 0,m] with i ⟨k,hk,y,z⟩ d a b
  have u := Risk.give (a b) (fun f _ => by unfold massBound;positivity)
    (by positivity : 0 < M/δ*(cs i).D^3)
  refine u.mono (fun fl _ r => ⟨k,hk,y,?_⟩) ?_
  · change massBound _ _ + (cs i).D^3 ≤ _
    have v := (div_le_iff₀ e).mp z
    linarith [mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (cs i).D^3)]
  · rw [inv_mul_eq_div,div_le_iff₀ (by positivity),←mul_assoc,mul_div_cancel₀ _ hd.ne']

#print axioms Series.slow
end FH.G22
