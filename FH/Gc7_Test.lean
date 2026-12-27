/-
FH.Gc7_Test. All trial probabilities and the extra flag stay fixed when the edge charges decrease by one.
-/
import FH.Gc7_Den
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def test (rk : FHG.RankRule) (P : Params) (H : ℝ≥0∞)
    (Q : Box) (lam : Record) (G : FHG.Graph) (Fl : List FHG.Flag)
    (e : FHG.Flag) (fl : FreeList) : ℝ≥0∞ :=
  let h : FHG.MHist := ⟨Q,lam,G,fl,false⟩
  (Fl.map fun F => F.prob rk P H h).prod * e.prob rk P H h

theorem probability (rk : FHG.RankRule) (P : Params) (H : ℝ≥0∞)
    (e : FHG.Flag) (h : FHG.MHist) : e.prob rk P H h ≤ 1 := by
  unfold FHG.Flag.prob FHG.Flag.probR
  have z : ∀ n : ℕ, (1 - e.padmR P H (FHG.candRec rk h)) ^ n ≤ 1 :=
    fun _ => pow_le_one₀ (zero_le _) tsub_le_self
  dsimp only
  split
  · split <;> simp
  · exact z _
  · split
    · exact le_rfl
    · exact z _

theorem bounded (rk : FHG.RankRule) (P : Params) (H : ℝ≥0∞)
    (Q : Box) (lam : Record) (G : FHG.Graph) (Fl : List FHG.Flag)
    (e : FHG.Flag) (fl : FreeList) : test rk P H Q lam G Fl e fl ≤ 1 := by
  have a (h : FHG.MHist) : (Fl.map fun F => F.prob rk P H h).prod ≤ 1 := by
    induction Fl with
    | nil => simp
    | cons f L ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_le_one' (probability _ _ _ _ _) ih
  exact mul_le_one' (a _) (probability _ _ _ _ _)

theorem same (h : FHGR.RkCh rk) (P : Params) (H : ℝ≥0∞)
    (Q : Box) (lam : Record) (G : FHG.Graph) (Fl : List FHG.Flag)
    (e : FHG.Flag) (fl : FreeList) :
    test rk P H Q lam (FHGR.lowG G) Fl e fl = test rk P H Q lam G Fl e fl := by
  have c : FHG.candRec rk ⟨Q,lam,FHGR.lowG G,fl,false⟩ = FHG.candRec rk ⟨Q,lam,G,fl,false⟩ := by
    funext R
    unfold FHG.candRec
    rw [FHGR.capsOf_low h]
    rfl
  simp only [test,FHG.Flag.prob,c]
#print axioms bounded
#print axioms same
end FH.Gc7
