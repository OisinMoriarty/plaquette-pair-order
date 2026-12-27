/-
Toll, part 3. The ordinary potential with inserted marks: increments, the sum over supports through
a cell, and the price of ignoring the graph marks, from General.Good at the earlier stages.
-/
import FH.Clip_NP_Inset_Inc
import FH.Marks_Price
import FH.Marks_Through
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.RiskH.Inset FH.RiskH.NP.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
open FH.RiskH.Prim (hit diff_charge unchanged hit_le Zplain)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
open FH.HI
local notation "Y" => FHG.Fld.zero
local notation "H0" => FHG.Fld.zero.hor

theorem torus_marks (mk : FHG.Marks) (hv : s.Valid) {n : ℕ} [NeZero n] (hp : s.Period (k+1) n n)
    (prev : ∀ j < k+1, General.Good s j) (hn : 1 + (n : ℝ) ≤ 211 * s.c.ϱ * s.R k)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |s.ΦT n n (k+1) X ω mk - s.ΦT n n k X ω mk| ≤
      charge s.c * (xj s.c s.q.R₀ k * s.R k ^ 12) := by
  let β : Finset Cell → ℝ := fun X => if fits n n X then
    (FH.RiskH.NP.Inset.budget s n n H0 k (img n n X)).toReal else 0
  have ha (X : Finset Cell) : |s.ΦT n n (k+1) X ω mk - s.ΦT n n k X ω mk| ≤ β X := by
    unfold Data.ΦT FH.R6.prefTB β
    by_cases h0 : s.g = 0 ∧ pinIn X ω
    · rw [if_pos h0,if_pos h0,sub_self,abs_zero]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0,if_neg h0]
    by_cases hf : fits n n X
    · rw [if_pos hf,if_pos hf,if_pos hf]
      exact valB_diff hv hp prev (cx_zero_le (thin_ok hv.hc hv.hA) hv.h1 _) hf _
        (fun p => h0 ⟨p.1,General.pin_shift _ _ p.2⟩) _
    · rw [if_neg hf,if_neg hf,if_neg hf,sub_self,abs_zero]
  have hb : ∑ X ∈ T, (1 + (FH.cdiam X : ℝ)) ^ 6 * β X ≤
      4 * (1 + (n:ℝ)) ^ 12 * xj s.c s.q.R₀ k :=
    fibre (prior hv hp H0 false prev) (xj0 hv.hc hv.h1 k) le_rfl le_rfl z T ht
  refine le_trans (Finset.sum_le_sum fun X _ => (ha X).trans ?_) (hb.trans ?_)
  · exact le_mul_of_one_le_left ((abs_nonneg _).trans (ha X)) (one_le_pow₀ (by simp))
  calc
    _ ≤ 4 * (211 * s.c.ϱ * s.R k) ^ 12 * xj s.c s.q.R₀ k := by
      have := xj0 hv.hc hv.h1 k
      gcongr
    _ = _ := by unfold charge; ring

theorem inc_marks (mk : FHG.Marks) (hv : s.Valid) (prev : ∀ j < k, General.Good s j) :
    Steps s.c s.q.R₀ (fun i X w _ => s.Φ i X w mk) k := by
  intro i hi ω z T ht
  let n := sid (s.R (i+1))
  obtain ⟨hn,he⟩ := sid_ge (s.R (i+1))
  have hp : s.Period (i+1) n n := ⟨he,he,hn,hn⟩
  dsimp only
  rw [← hv.rep _ _ _ hp,← hv.rep _ _ _ (hp.lower hv (Nat.le_succ i))]
  exact torus_marks mk hv hp (fun j hj => prev j (by omega)) (sid_bound hv.hc hv.h1 i) ω z T ht

/-- The ordinary potential through one cell, with any marks. -/
theorem through (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (mk : FHG.Marks) (ω : History) (z : Cell) (T : Finset (Finset Cell))
    (ht : ∀ X ∈ T, z ∈ X) : ∑ X ∈ T, |s.Φ k X ω mk| ≤ 1 / 40 :=
  through_cell (Φ:=fun i X w _ => s.Φ i X w mk) hv.hc hv.h1 hv.ho
    (fun _ _ => FH.R6.prefB_zero ..) (inc_marks mk hv prev) ω z T ht

theorem price_shift (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (p : Finset Cell → Prop) [DecidablePred p] (ω : History) (m mk : FHG.Marks) :
    |(∑' X, if p X then s.Φ k X ω (m++mk) else 0) -
      ∑' X, if p X then s.Φ k X ω m else 0| ≤ (hit mk).card / (20:ℝ) :=
  diff_charge p (fun X => s.Φ k X ω (m++mk)) (fun X => s.Φ k X ω m)
    (unchanged (s:=s) (k:=k) ω m mk) (through hv prev (m++mk) ω) (through hv prev m ω)

theorem shift (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (Q : Box) (e : FHG.ExtM)
    (mk : FHG.Marks) (ω : History) :
    |FHG.PhiOnM (s.Φ k) Q e mk ω - FHG.PhiOnM (s.Φ k) Q e [] ω| ≤
      (hit mk).card / (20:ℝ) := by
  cases e with
  | open_ => exact price_shift hv prev Q.inside ω [] mk
  | cond h m =>
    simpa only [FHG.PhiOnM,List.append_nil] using price_shift hv prev Q.meets (merge h ω) m mk

theorem graph_shift (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (Q : Box) (e : FHG.ExtM) (G : FHG.Graph) (h : FHGR.U.NoIso G) (ω : History) :
    |FHG.PhiOnM (s.Φ k) Q e G.marks ω - FHG.PhiOnM (s.Φ k) Q e [] ω| ≤ (G.E:ℝ) / 10 := by
  have hn : ((hit G.marks).card:ℝ) ≤ 2 * G.E := by exact_mod_cast hit_le G h
  exact (shift hv prev Q e G.marks ω).trans (by linarith)

theorem zplain_cost (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (Q : Box) (ext : FHG.ExtM) (G : FHG.Graph) (h : FHGR.U.NoIso G)
    (lam : Record) (f : FHG.FreeList → ℝ≥0∞) :
    Zplain s.P s.g (s.Φ k) ext Q lam G f ≤ er (Real.exp ((G.E : ℝ)/10)) *
      FHG.ZG s.P s.g 0 (s.Φ k) ext Q lam G f := by
  have hz : FHG.edgeX Q 1 G (fun _ => 0) = 0 := by simp [FHG.edgeX]
  rw [Zplain,FHG.ZG,hz,Real.exp_zero,mul_one,mul_left_comm (er (Real.exp _))]
  refine mul_le_mul_of_nonneg_left (FH.RiskH.Prim.kernel_le _ _ _ _ _ _ _ fun ω => ?_) (zero_le _)
  linarith [(abs_le.mp (graph_shift hv prev Q ext G h ω)).1]

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.through
#print axioms FH.RiskH.NP.Toll.zplain_cost
