import FH.G22_Sharp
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

def dues (Y : Fixd) (cs : ℕ → Case) (ws : ℕ → Wit) (v : Trial) :=
  debt Y (cs v.1) (ws v.1) v.2

theorem Sharp.answers (h : Sharp rk Y cs ws es n U Z q B) (E : Finset Vec) (p : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ v in (U : Filter Trial), ∀ a, Valid E j a →
      dues Y cs ws v + val (cs v.1) (ws v.1) v.2 j a ≤
        qAvg q j a + B + ε + 3*ε*Z := by
  filter_upwards [h.selected.tests h.obey E] with j f
  filter_upwards [f ε p,h.budget j,h.selected.top.eventually (h.tiny ε p)]
    with v g t z a u
  have r := g a u
  rw [score_eq t.pos t.dim (h.amp _)] at r
  have d : 0 < (cs v.1).T := by
    have := t.pos
    have : 0 < (cs v.1).a := amp_pos _ _ t.pos
    rw [time_eq];positivity
  have x := (abs_le.mp (t.bound (a:=shift _ _) p.le fun i _ => z i)).2
  unfold dues
  linarith only [le_of_mul_le_mul_left r d,x]

theorem Sharp.dues (h : Sharp rk Y cs ws es n U Z q B)
    (hq : QOk q cq Cq) : ∀ᶠ v in (U : Filter Trial),
        G22.dues Y cs ws v ≤ B + 1 + 3*Z := by
  obtain ⟨j,f⟩ := (h.answers {0} one_pos).exists
  filter_upwards [f] with v g
  have r := g (fun _ => 0) (fun _ _ => ⟨fun _ => Finset.mem_singleton_self _,fun _ => rfl⟩)
  simpa only [val,form,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,
    qAvg,qSum,qzero hq,zero_add,add_zero,mul_one] using r

#print axioms Sharp.answers
#print axioms Sharp.dues
end FH.G22
