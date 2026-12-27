/-
Control both signs of the ordinary open interaction at the very
same parameters. No exterior extension is needed in this range.
-/
import FH.Window_Torus
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

open FH.P
variable {Φ : ℕ → FHG.MPot}
theorem cell (hc : c.Ok) (h1 : 1 ≤ R₀) (hs : 80 * charge c * c.C4 ≤ R₀)
    (hzero : ∀ X ω, Φ 0 X ω [] = 0) (hstep : Steps c R₀ Φ k)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |Φ k X ω []| ≤ 1 / 40 / R₀ ^ 178 := by
  have aux : ∑ X ∈ T, |Φ k X ω []| ≤
      charge c * ∑ i ∈ Finset.range k, xj c R₀ i * c.Rj R₀ i ^ 12 := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      have ho := ih (fun i hi => hstep i (by omega))
      have hn := hstep k k.lt_succ_self ω z T ht
      refine le_trans ?_ (add_le_add ho hn)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => ?_
      exact le_trans (le_of_eq (by congr 1; ring : |Φ (k+1) X ω []| =
        |Φ k X ω [] + (Φ (k+1) X ω [] - Φ k X ω [])|)) (abs_add_le _ _)
  have hc0 : 0 ≤ charge c := by unfold charge; positivity
  have hpos : 0 < R₀ := by linarith
  refine aux.trans ((mul_le_mul_of_nonneg_left (full hc h1 k) hc0).trans ?_)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  field_simp
  linarith

theorem open_abs (hc : c.Ok) (h1 : 1 ≤ R₀) (hsm : 80 * charge c * c.C4 ≤ R₀)
    (hzero : ∀ X ω, Φ 0 X ω [] = 0) (hemp : ∀ ω, Φ k ∅ ω [] = 0)
    (hstep : Steps c R₀ Φ k) {Q : Box} (hcube : Q.IsCube) (hs : 128 ≤ Q.s)
    (ω : History) : |FHG.PhiOnM (Φ k) Q .open_ [] ω| ≤ Q.s ^ 3 / 2 / R₀ ^ 178 := by
  change |(∑' X, if Q.inside X then Φ k X ω [] else 0)| ≤ _
  rw [tsum_eq_sum (s:=(Tb Q).powerset)]
  swap
  · intro X hX
    exact if_neg (fun hi => hX (Finset.mem_powerset.mpr (inside_tb hi)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ X ∈ (Tb Q).powerset, ∑ z ∈ Tb Q, if z ∈ X then |Φ k X ω []| else 0 := by
      refine Finset.sum_le_sum fun X hX => ?_
      by_cases hx : X.Nonempty
      · obtain ⟨z,hz⟩ := hx
        refine le_trans ?_ (Finset.single_le_sum (f:=fun z => if z ∈ X then |Φ k X ω []| else 0)
          (fun z _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_powerset.mp hX hz))
        dsimp only
        rw [if_pos hz]
        split_ifs
        · exact le_rfl
        · rw [abs_zero];exact abs_nonneg _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hx]
        simp [hemp]
    _ = ∑ z ∈ Tb Q, ∑ X ∈ (Tb Q).powerset, if z ∈ X then |Φ k X ω []| else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _z ∈ Tb Q, ((1/40:ℝ) / R₀ ^ 178) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_filter]
      exact cell hc h1 hsm hzero hstep ω z _ (fun X hX => (Finset.mem_filter.mp hX).2)
    _ ≤ Q.s ^ 3 / 2 / R₀ ^ 178 := by
      have hq : 0 < R₀ := by linarith
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [tb_card hcube hs]

theorem free (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (h : Input s k hor V e G x ρ) (ω : History) :
    |FHG.PhiOnM (s.Φ k) V.1 .open_ [] ω| ≤ err s k := by
  have hs := hv.volume V.1 ((hv.he k).ge.trans h.lo)
  have ht := open_abs (Φ:=s.Φ) hv.hc hv.h1 hv.ho (fun _ _ => FH.R6.prefB_zero ..)
    (fun _ => FH.R6.prefB_empty ..) (hv.inc prev) V.2.1 hs ω
  have hq : 0 < s.q.R₀ := by linarith [hv.h1]
  unfold err
  refine ht.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right ?_ (by norm_num)) (by positivity))
  exact pow_le_pow_left₀ (by linarith) h.hi _
end FH.RiskH.Window
#print axioms FH.RiskH.Window.free
