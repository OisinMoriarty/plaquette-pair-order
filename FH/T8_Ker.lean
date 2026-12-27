/-
The R7_Ker interval estimate with simultaneous disjoint prescribed actions. The only altered step is identification of the run by its one-site projections.
-/
import FH.T8_Tie
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}
open FH.Fin
theorem kernel_ties (P : Params) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {β E : ℝ} (hb : ∀ i, |b i| ≤ β) {Φ : History → ℝ} (hΦ : ∀ h, -E ≤ Φ h) (Q : Box) {w w' : Word} {pres : List Timed}
    (p : List It) (hp : pres.Perm (acs p)) (ho : p.Pairwise ready) (hin : ∀ q ∈ frs p, Q.t0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ Q.t1) (hok : ∀ q ∈ frs p, q.1.ok Q.sites)
    {v : Word} (hr : runI p w = some v) (hv : ∀ x ∈ Q.sites, v x = w' x) :
    ENNReal.ofReal (((frs p).map fun q => amplitude P g q.1 * (q.2.2 - q.2.1)).prod * Real.exp (-(Xp P Q β E (frs p).length))) ≤ kernel P g b Φ Q w w' pres := by
  classical
  set n := (frs p).length with hn
  set F : Fin n → FreeEvent × ℝ × ℝ := fun i => (frs p)[i] with hF
  have fm : ∀ i, F i ∈ frs p := fun i => List.getElem_mem _
  set ev : Fin n → FreeEvent := fun i => (F i).1
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Ioo (F i).2.1 (F i).2.2 with hS
  have amp0 : ∀ e, 0 ≤ amplitude P g e := fun e => by
    have := P.hτ; cases e <;> simp only [amplitude] <;> positivity
  have fa : ∀ ts ∈ S, List.Forall₂ InT (frs p) (List.ofFn ts) := fun ts h => by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i h1 h2 => ?_⟩
    have := h ⟨i, h1⟩ (Set.mem_univ _)
    simpa [hF, InT] using this
  have sub : S ⊆ simplex Q n := fun ts h => by
    refine ⟨?_, fun i => ?_⟩
    · have := free_sorted p _ (fa ts h) ho
      rw [List.pairwise_ofFn] at this; exact fun i j hij => this hij
    · have h1 := h i (Set.mem_univ _); have h2 := hin _ (fm i)
      exact ⟨h2.1.trans_lt h1.1, h1.2.trans_le h2.2.2⟩
  have eqL : ∀ ts ∈ S, run (allActs pres ts ev) w = some v := fun ts h => by
    have f := fa ts h
    refine agree ((inst_perm p _ f).trans (hp.symm.append (List.Perm.of_eq ?_))) (inst_sorted p _ f ho) ?_
    · refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
      simp [ev, hF, mkT]
    · rw [run_inst p _ _ f]; exact hr
  have low : ∀ ts ∈ S, ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) ≤ weight P g b Φ Q w w' pres ts ev := fun ts h => by
    unfold weight
    simp only
    rw [if_pos ⟨fun i => hok _ (fm i), v, eqL ts h, hv⟩]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ => amp0 _))
    set l := allActs pres ts ev
    have o1 : |occupation Q w l| ≤ 2 * Q.vol := by have := occ_bd Q w l; rw [mul_assoc, sites_card] at this; exact this
    have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen.le; positivity
    have o2 := cur_bd P Q ev hb o1 v0
    have o3 : |P.τ * P.μ * occupation Q w l| ≤ P.τ * |P.μ| * (2 * Q.vol) := by
      rw [abs_mul, abs_mul, abs_of_pos P.hτ]
      exact mul_le_mul_of_nonneg_left o1 (mul_nonneg P.hτ.le (abs_nonneg _))
    have a1 := (abs_le.1 o2).1; have a2 := (abs_le.1 o3).1; have a3 := hΦ ⟨w, l⟩
    unfold Xp; linarith
  have vol : volume S = ENNReal.ofReal (∏ i, ((F i).2.2 - (F i).2.1)) := by
    rw [hS, Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg fun i _ => by have := hin _ (fm i); linarith]
  have prod : ∀ f : FreeEvent × ℝ × ℝ → ℝ, ((frs p).map f).prod = ∏ i, f (F i) := fun f => by
    rw [← List.prod_ofFn]; congr 1
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => by simp [hF]
  calc _ = ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) * volume S := by
        rw [vol, ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => amp0 _) (Real.exp_pos _).le), prod, Finset.prod_mul_distrib]
        congr 1; ring
    _ = ∫⁻ _ in S, ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ts in S, weight P g b Φ Q w w' pres ts ev := setLIntegral_mono' (MeasurableSet.univ_pi fun i => measurableSet_Ioo) low
    _ ≤ ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev := lintegral_mono_set sub
    _ ≤ ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev := ENNReal.le_tsum ev

    _ ≤ _ := ENNReal.le_tsum n
end FH.T8
#print axioms FH.T8.kernel_ties
