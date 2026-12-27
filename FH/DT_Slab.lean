/-
Probability of multiple timestamps in a short interval. The proof is for any nonnegative density concentrated on the ordered simplex and obeying the local time change estimate.
-/
import FH.DT_GainJ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical
variable {m n H l p : ℕ} {a s C : ℝ} {rev : Bool} {ts : Fin n → ℝ}
abbrev Times (n : ℕ) := Fin n → ℝ
structure Stable (C : ℝ) (m : ℕ) (g : Times n → ℝ≥0∞) : Prop where
  ms : Measurable g
  reg : ∀ ts, g ts ≠ 0 → StrictMono ts ∧ ∀ i, 0 < ts i ∧ ts i < m
  bound : ∀ ts us T, Retime m ts us T → g ts ≤ er (Real.exp (C*T.card)) * g us

def density (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) (x : Word)
    (ev : Fin n → FreeEvent) : Times n → ℝ≥0∞ :=
  (simplex (cubeBox (m/b₀)) n).indicator (wT P Φ m b x ev)

theorem density_stable {ε : ℝ} {Φp : State → ℕ → FHG.MPot} {S : State}
    (pf : FHG.PotOkM ε (Φp S m)) (hd : b₀ ∣ m) (hm : 0 < m)
    (P : Params) (b : V3_D) (x : Word) (ev : Fin n → FreeEvent) :
    Stable costTime m (density P (tor Φp S) m b x ev) := by
  refine ⟨(wT_meas (tor_meas pf) b x ev).indicator (DR.simplex_meas _ _),?_,?_⟩
  · intro ts ht
    have u := Set.mem_of_indicator_ne_zero ht
    obtain ⟨h,r⟩ := u
    rw [(cube_len hd hm).1,(cube_len hd hm).2] at r
    exact ⟨h,r⟩
  · intro ts us T r
    unfold density
    by_cases h : ts ∈ simplex (cubeBox (m/b₀)) n
    · have u : us ∈ simplex (cubeBox (m/b₀)) n := by
        refine ⟨r.mono,?_⟩
        rw [(cube_len hd hm).1,(cube_len hd hm).2]
        exact r.rng
      rw [Set.indicator_of_mem h,Set.indicator_of_mem u]
      exact w_shift pf hd hm P b x ev h r
    · rw [Set.indicator_of_notMem h]; exact zero_le _

variable {g : Times n → ℝ≥0∞}
def move (rev : Bool) (a s : ℝ) (H l : ℕ) (g : Times n → ℝ≥0∞) (ts : Times n) : ℝ≥0∞ :=
  if Good H n l s then
    (∏ i, er (jac rev a s (rad H n l) (rad H n (l+1)) (ts i))) *
      g (stretch rev a s (rad H n l) (rad H n (l+1)) ∘ ts)
  else 0

theorem Stable.move (hg : Stable C m g) (rev : Bool) (a s : ℝ) (H l : ℕ) :
    Measurable (move rev a s H l g) ∧ (∫⁻ ts, move rev a s H l g ts) ≤ ∫⁻ ts, g ts := by
  unfold Alter.move
  by_cases h : Good H n l s
  · simp only [if_pos h]
    exact ⟨(h.2.ok rev a).ms hg.ms,(h.2.ok rev a).pi hg.ms⟩
  · simp only [if_neg h,lintegral_zero]
    exact ⟨measurable_const,zero_le _⟩

theorem Stable.pt (hg : Stable C m g) (hC : 0 ≤ C) (ha : Amp C H) (s0 : 0 < s)
    (ss : s < seed H n) (fit : Fits m rev a) (hp : 1 ≤ p) (ts : Times n) :
    g ts * HX.Sh.ind (p ≤ (box rev a s ts).card) ≤
      er ((s / seed H n)^p) * ∑ l ∈ Finset.range n, Alter.move rev a s H l g ts := by
  by_cases h : p ≤ (box rev a s ts).card
  · rw [ind_t h,mul_one]
    by_cases z : g ts = 0
    · rw [z]; exact zero_le _
    obtain ⟨l,hl,d,k⟩ := scale hC ha s0 ss (hp.trans h)
    refine le_trans (b := er ((s / seed H n)^p) * Alter.move rev a s H l g ts) ?_
      (mul_le_mul_left' (Finset.single_le_sum (f := fun l => Alter.move rev a s H l g ts)
      (fun _ _ => zero_le _) hl) _)
    obtain ⟨mono,rng⟩ := hg.reg ts z
    rw [Alter.move,if_pos d,← mul_assoc]
    refine (hg.bound ts _ _ (d.2.retime fit mono rng)).trans (mul_le_mul_right' ?_ _)
    have seed0 := seed_pos H n
    have gj := gain ha hC (rad_step H n l) seed0 d.1 ss.le d.2 h k
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => ((d.2.ok rev a).pos (ts i)).le),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left gj (by positivity)))
    rw [← mul_assoc,← mul_pow]
    field_simp; simp
  · rw [ind_f h,mul_zero]; exact zero_le _

theorem Stable.slab (hg : Stable C m g) (hC : 0 ≤ C) (ha : Amp C H)
    (s0 : 0 < s) (fit : Fits m rev a) (hp : 1 ≤ p) :
    (∫⁻ ts, g ts * HX.Sh.ind (p ≤ (box rev a s ts).card)) ≤
      er (((n:ℝ)+1) * (s / seed H n)^p) * ∫⁻ ts, g ts := by
  have d0 := seed_pos H n
  by_cases ss : s < seed H n
  · refine (lintegral_mono (hg.pt hC ha s0 ss fit hp)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finset_sum _ (fun l _ => (hg.move rev a s H l).1)]
    refine (mul_le_mul_left' (Finset.sum_le_sum (fun l _ => (hg.move rev a s H l).2)) _).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),mul_comm _ (n:ℝ)]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) _
  · have u : 1 ≤ ((n:ℝ)+1) * (s/seed H n)^p :=
      one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ ((one_le_div d0).2 (not_lt.1 ss)))
    refine le_trans (b := ∫⁻ ts, g ts) (lintegral_mono fun ts => mul_le_of_le_one_right' ?_) ?_
    · unfold HX.Sh.ind; split <;> simp
    · exact le_mul_of_one_le_left' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal u)

end Alter
end FH.DT
#print axioms FH.DT.Alter.density_stable
#print axioms FH.DT.Alter.Stable.slab
