/-
FH.PA_Ev: the Dyson expansion of a finite matrix written as a sum over EVENTS (l. 355, "exact expansion"), in `[0,∞]`.
`evB f c`: the matrix with entries `∑_e c_e 1[f_e(α) = β]`, `f_e` a partial map on the finite set `K`; `rn`: the state after a list of events; `oc`: `∫ a` along the path.
`dyson_ev`: `Tr e^{t(-diag a + evB)}` is the sum over initial states, numbers, lists of events and the integral over ordered times. No axioms, no `sorry`.
-/
import FH.AR_Mass
import FH.P_Exp

open MeasureTheory Matrix FH.AR FH.HX.Pm
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PA
variable {K Ev : Type} [Fintype K] [DecidableEq K] [Fintype Ev] (a : K → ℝ) (f : Ev → K → Option K) (c : Ev → ℝ)
/-- `∑_e c_e 1[f_e(α) = β]` -/
def evB : Matrix K K ℂ := fun β α => ((∑ e, if f e α = some β then c e else 0 : ℝ) : ℂ)
/-- state after the events -/
def rn : (n : ℕ) → (Fin n → Ev) → K → Option K
  | 0, _, α => some α
  | n+1, ev, α => (rn n (Fin.init ev) α).bind (f (ev (Fin.last n)))
/-- `a` at a state, `0` at none -/
def ao (o : Option K) : ℝ := o.elim 0 a
/-- `∫_0^t a` along the path -/
def oc : (n : ℕ) → (Fin n → ℝ) → (Fin n → Ev) → K → ℝ → ℝ
  | 0, _, _, α, t => t * a α
  | n+1, u, ev, α, t => (t - u (Fin.last n)) * ao a (rn f (n+1) ev α) + oc n (Fin.init u) (Fin.init ev) α (u (Fin.last n))
theorem oc_cont : ∀ (n : ℕ) (ev : Fin n → Ev) (α : K), Continuous fun p : (Fin n → ℝ) × ℝ => oc a f n p.1 ev α p.2
  | 0, ev, α => by show Continuous fun p : (Fin 0 → ℝ) × ℝ => p.2 * a α; fun_prop
  | n+1, ev, α => by
    have h := (oc_cont n (Fin.init ev) α).comp (f := fun p : (Fin (n+1) → ℝ) × ℝ => ((Fin.init p.1 : Fin n → ℝ), p.1 (Fin.last n)))
      (by refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
          · show Continuous fun p : (Fin (n+1) → ℝ) × ℝ => p.1 i.castSucc; fun_prop
          · fun_prop)
    show Continuous fun p : (Fin (n+1) → ℝ) × ℝ => (p.2 - p.1 (Fin.last n)) * ao a (rn f (n+1) ev α) + oc a f n (Fin.init p.1) (Fin.init ev) α (p.1 (Fin.last n))
    exact Continuous.add (by fun_prop) h
/-- weight of a list of events -/
def we (n : ℕ) (u : Fin n → ℝ) (ev : Fin n → Ev) (α : K) (t : ℝ) : ℝ := (∏ i, c (ev i)) * Real.exp (-oc a f n u ev α t)
theorem we_cont (n : ℕ) (ev : Fin n → Ev) (α : K) (t : ℝ) : Continuous fun u => we a f c n u ev α t :=
  continuous_const.mul (Real.continuous_exp.comp ((oc_cont a f n ev α).comp (f := fun u : Fin n → ℝ => (u, t)) (by fun_prop)).neg)
/-- sum over the lists that lead from `α` to `β` -/
def sw' (n : ℕ) (u : Fin n → ℝ) (β α : K) (t : ℝ) : ℝ := ∑ ev : Fin n → Ev, if rn f n ev α = some β then we a f c n u ev α t else 0
theorem sw'_cont (n : ℕ) (β α : K) (t : ℝ) : Continuous fun u => sw' a f c n u β α t :=
  continuous_finset_sum _ fun ev _ => by split_ifs; exacts [we_cont a f c n ev α t, continuous_const]
theorem dk_ev (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (β α : K) : dk a (evB f c) n t β α = ∫ u in Simp n t, ((sw' a f c n u β α t : ℝ) : ℂ) := by
  induction n generalizing t β with
  | zero =>
    have hS : Simp 0 t = Set.univ := by ext u; simp [Simp, StrictMono]
    rw [hS, Measure.restrict_univ]
    have : ∀ u : Fin 0 → ℝ, ((sw' a f c 0 u β α t : ℝ) : ℂ) = dk a (evB f c) 0 t β α := by
      intro u
      unfold sw' dk
      rw [Fintype.sum_unique]
      unfold we rn oc
      by_cases h : β = α
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [this, integral_const]
    simp [Measure.real, volume_pi]
  | succ n ih =>
    rw [simp_succ (f := fun u => ((sw' a f c (n+1) u β α t : ℝ) : ℂ)) ht (Complex.continuous_ofReal.comp (sw'_cont a f c (n+1) β α t)), dk_succ]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    have key : ∀ u : Fin n → ℝ, ((sw' a f c (n+1) (Fin.snoc u s) β α t : ℝ) : ℂ) = ∑ κ, (Real.exp (-(t - s) * a β) : ℂ) * evB f c β κ * ((sw' a f c n u κ α s : ℝ) : ℂ) := by
      intro u
      unfold sw' evB
      rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Ev)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      have q : ∀ (e : Ev) (ev : Fin n → Ev), (Fin.snocEquiv (fun _ : Fin (n+1) => Ev)) (e, ev) = (Fin.snoc ev e : Fin (n+1) → Ev) := fun _ _ => rfl
      have e1 : ∀ (ev : Fin n → Ev) (e : Ev), (if rn f (n+1) (Fin.snoc ev e : Fin (n+1) → Ev) α = some β then we a f c (n+1) (Fin.snoc u s) (Fin.snoc ev e : Fin (n+1) → Ev) α t else 0) =
          ∑ κ, Real.exp (-(t - s) * a β) * (if f e κ = some β then c e else 0) * (if rn f n ev α = some κ then we a f c n u ev α s else 0) := by
        intro ev e
        have r : rn f (n+1) (Fin.snoc ev e : Fin (n+1) → Ev) α = (rn f n ev α).bind (f e) := by
          show (rn f n (Fin.init (Fin.snoc ev e : Fin (n+1) → Ev)) α).bind _ = _; rw [Fin.init_snoc, Fin.snoc_last]
        rw [r]
        cases h : rn f n ev α with
        | none => simp
        | some κ =>
          rw [Finset.sum_eq_single κ (fun κ' _ hk => by rw [if_neg (fun h => hk (Option.some.inj h).symm), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          show (if f e κ = some β then _ else _) = _
          by_cases h2 : f e κ = some β
          · rw [if_pos h2, if_pos h2]
            unfold we
            have o : oc a f (n+1) (Fin.snoc u s : Fin (n+1) → ℝ) (Fin.snoc ev e : Fin (n+1) → Ev) α t = (t - s) * a β + oc a f n u ev α s := by
              show (t - (Fin.snoc u s : Fin (n+1) → ℝ) (Fin.last n)) * ao a (rn f (n+1) (Fin.snoc ev e : Fin (n+1) → Ev) α) + oc a f n (Fin.init (Fin.snoc u s : Fin (n+1) → ℝ)) (Fin.init (Fin.snoc ev e : Fin (n+1) → Ev)) α ((Fin.snoc u s : Fin (n+1) → ℝ) (Fin.last n)) = _
              rw [r, h, Fin.init_snoc, Fin.init_snoc, Fin.snoc_last]
              show (t - s) * ao a (f e κ) + _ = _
              rw [h2]; rfl
            rw [o, Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [neg_add, Real.exp_add, neg_mul]; ring
          · rw [if_neg h2, if_neg h2]; ring
      simp only [q, e1]
      rw [Finset.sum_congr rfl fun ev _ => Finset.sum_comm, Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    simp only [key]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun κ _ => ?_
      rw [integral_const_mul, ih hs.1 κ]
    · intro κ _
      exact Integrable.const_mul (simp_int (Complex.continuous_ofReal.comp (sw'_cont a f c n κ α s))) _
theorem sw'_nonneg (hc : ∀ e, 0 ≤ c e) (n : ℕ) (u β α t) : 0 ≤ sw' a f c n u β α t := Finset.sum_nonneg fun ev _ => by
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => hc _) (Real.exp_pos _).le
  · exact le_rfl
/-- **Dyson expansion as a sum over events, in `[0,∞]`** -/
theorem dyson_ev (hc : ∀ e, 0 ≤ c e) {t : ℝ} (ht : 0 ≤ t) (β α : K) :
    ENNReal.ofReal (E ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + evB f c)) β α).re =
      ∑' n : ℕ, ∑ ev : Fin n → Ev, ∫⁻ u in Simp n t, if rn f n ev α = some β then ENNReal.ofReal (we a f c n u ev α t) else 0 := by
  obtain ⟨X, hX⟩ := isExp_exists (-(diagonal fun k => (a k : ℂ)) + evB f c) t
  have e0 : E ((t:ℂ) • (-(diagonal fun k => (a k : ℂ)) + evB f c)) β α = X β α := by rw [isExp_eq hX β α]; rfl
  obtain ⟨h, -⟩ := event_rec a (evB f c) ht hX β α
  have I : ∀ n, dk a (evB f c) n t β α = ((∫ u in Simp n t, sw' a f c n u β α t : ℝ) : ℂ) := fun n => by rw [dk_ev a f c n ht, integral_complex_ofReal]
  simp only [I] at h
  have h' := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h'
  rw [e0, ← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun u => sw'_nonneg a f c hc n u β α t) h'.summable]
  refine tsum_congr fun n => ?_
  have hi : IntegrableOn (fun u => sw' a f c n u β α t) (Simp n t) := by
    have := (simp_int (n := n) (t := t) (Complex.continuous_ofReal.comp (sw'_cont a f c n β α t))).re
    simpa using this
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => sw'_nonneg a f c hc n u β α t), ← lintegral_finset_sum]
  · refine lintegral_congr fun u => ?_
    unfold sw'
    rw [ENNReal.ofReal_sum_of_nonneg fun ev _ => by
      split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun i _ => hc _) (Real.exp_pos _).le
      · exact le_rfl]
    exact Finset.sum_congr rfl fun ev _ => by split_ifs <;> simp
  · intro ev _
    split_ifs
    · exact ENNReal.measurable_ofReal.comp (we_cont a f c n ev α t).measurable
    · exact measurable_const
end FH.PA
#print axioms FH.PA.dyson_ev
