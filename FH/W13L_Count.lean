/-
FH.W13L_Count. Under the whole-torus measure with marks G, at zero rate, almost every history is closed and all its events
except the units of G are moves. Hence the jet of the weight has localized norm at most C (V (1+moves) (1+units))^4.
-/
import FH.W13L_Torus
import FH.W13L_Lists
import FH.W13_EffInt
import FH.HY_Mom
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys
open FH.HY (KK_m)
local notation "er" => ENNReal.ofReal
attribute [local instance] Wt.loc

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E]

theorem nE_len (ω : Hs d) : nE ω = (acs ω).length := by unfold acs nE; simp
theorem KK_len (ω : Hs d) : FH.HY.KK ω = (((acs ω).filter fun a => isMv a.2).length : ℝ) := by
  unfold FH.HY.KK acs
  rw [← List.countP_eq_length_filter]
  have key : ∀ (n : ℕ) (f : Fin n → ℝ × Ac d), (∑ i, if isMv (f i).2 = true then (1:ℝ) else 0) =
      ((List.ofFn f).countP fun a => isMv a.2 : ℕ) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_succ, List.ofFn_succ, List.countP_cons, ih fun i => f i.succ]
      push_cast
      split_ifs <;> ring
  exact key _ fun i => (ω.2 i, ω.1.2.2 i)

theorem moves (P : Params) (G : Finset (MkB d J)) :
    ∀ᵐ γ : HB d J ∂muB P J 0 G, (nE γ.1 : ℝ) ≤ FH.HY.KK γ.1 + (unB G).length ∧ cls J γ.1 := by
  let S : Set (Hs d) := {ω | ¬ ((nE ω : ℝ) ≤ FH.HY.KK ω + (unB G).length ∧ cls J ω)}
  have mS : MeasurableSet S := by
    have m1 : Measurable fun ω : Hs d => (nE ω : ℝ) := FH.PD.nm_meas fun c => (c.1 : ℝ)
    exact ((measurableSet_le m1 (KK_m.add_const _)).inter FH.PD.cls_meas).compl
  have z : ∫⁻ γ : HB d J, S.indicator (fun _ => (1:ℝ≥0∞)) γ.1 ∂muB P J 0 G = 0 := by
    rw [FH.PF.muL_eq, FH.PF.muL_lint P 0 _ (measurable_const.indicator mS)]
    refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.2 fun n => Finset.sum_eq_zero fun ev _ => ?_
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    set ω := FH.PD.hc (unB G) α ev t with hω
    by_cases hc : ω ∈ {ω : Hs d | Can J ω} ∩ {ω | cls J ω}
    · rw [Set.indicator_of_mem hc]
      by_cases hp : ∃ i, ∃ e : EvT d, ω.1.2.2 i = .inl e ∧ e.1.isPin = true
      · obtain ⟨i,e,h1,h2⟩ := hp
        have : ∏ i, am P 0 (ω.1.2.2 i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1]; exact am_pin' h2)
        rw [this]; simp
      · have hS : ω ∉ S := by
          intro h
          apply h
          refine ⟨?_,hc.2⟩
          have pm : (acs (FH.PD.hc (unB G) α ev t)).Perm (lf ev t ++ unB G) := FH.PF.acs_hc (unB G) α ev t
          rw [← hω] at pm
          have l1 := pm.length_eq
          have l2 := (pm.filter fun a => isMv a.2).length_eq
          have all : ∀ a ∈ lf ev t, isMv a.2 = true := by
            intro a ha
            obtain ⟨i,hi⟩ := mem_lf.1 ha
            have hm : a ∈ acs ω := pm.mem_iff.2 (List.mem_append_left _ ha)
            obtain ⟨k,hk⟩ := mem_acs'.1 hm
            have hn : (ev i).1.isPin = false := by
              by_contra hh
              refine hp ⟨k,ev i,?_,Bool.eq_true_of_not_eq_false hh⟩
              have := (Prod.ext_iff.1 hk).2
              rw [← hi] at this
              exact this
            rw [← hi]; simp [isMv, hn]
          rw [List.filter_append, List.filter_eq_self.2 all, List.length_append] at l2
          rw [List.length_append] at l1
          rw [nE_len, KK_len, l1, l2]
          push_cast
          have : (0:ℝ) ≤ (((unB G).filter fun a => isMv a.2).length : ℝ) := Nat.cast_nonneg _
          linarith
        rw [Set.indicator_of_notMem hS, mul_zero]
    · rw [Set.indicator_of_notMem hc]
  have m2 : Measurable fun γ : HB d J => S.indicator (fun _ => (1:ℝ≥0∞)) γ.1 := (measurable_const.indicator mS).comp measurable_subtype_coe
  have := (lintegral_eq_zero_iff m2).1 z
  filter_upwards [this] with γ h
  by_contra hh
  have : γ.1 ∈ S := hh
  simp [Set.indicator_of_mem this] at h

variable {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}

theorem whole_nm (hp : LProbes b ε hor d J r ρ τ B) {γ : HB d J} (hl : cls J γ.1) :
    (Interface.wholeJ d J r ρ γ).nm ≤ 3 * Real.exp 1 * ((4*B*(2 * J * Fintype.card (Pl d) + 4)) * (1 + nE γ.1))^4 := by
  have hB := hp.one
  have hN : (0:ℝ) ≤ 2 * J * Fintype.card (Pl d) := by positivity
  have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  have h0 : 2 * (J:ℝ) * Fintype.card (Pl d) + 4 * nE γ.1 ≤ (2 * J * Fintype.card (Pl d) + 4) * (1 + nE γ.1) := by nlinarith
  have hC : 1 ≤ (4*B*(2 * J * Fintype.card (Pl d) + 4)) * (1 + nE γ.1) := by
    have a1 : (1:ℝ) ≤ 4*B*(2 * J * Fintype.card (Pl d) + 4) := by nlinarith
    nlinarith
  have h := path_mass (U := U) (T := T) (E := E) (d := d) (ι := Fin γ.1.1.1) hC 1
    (fun t x => (r.read t fun u => ((vl γ.1 x u).n : ℝ))) (fun _ => 1) (slp d J ρ γ.1) (fun _ => by simp)
    (Cf := B * ((2 * J * Fintype.card (Pl d) + 4) * (1 + nE γ.1))) (fun u => by
      have k := dens_total (zero_le_one.trans hB) (hp.each u).read γ.2 hl
      unfold rnorm at k
      rw [Finset.sum_comm] at k
      exact k.trans (mul_le_mul_of_nonneg_left h0 (zero_le_one.trans hB))) (le_of_eq (by ring)) (by
      have k : ∀ i, ∑ e, ‖slp d J ρ γ.1 i e‖ ≤ B := by
        intro i
        unfold slp
        rcases γ.1.1.2.2 i with v | v
        · exact hp.ord _ _
        · simpa using zero_le_one.trans hB
      have k2 := Finset.sum_le_card_nsmul Finset.univ _ B fun i _ => k i
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k2
      have k3 : ∑ i, ∑ e, ‖slp d J ρ γ.1 i e‖ ≤ nE γ.1 * B := k2
      have : (nE γ.1 : ℝ) * B ≤ B * (2 * J * Fintype.card (Pl d) + 4) * (1 + nE γ.1) := by
        have : (0:ℝ) ≤ B * nE γ.1 := by positivity
        have : 0 ≤ B * (2 * J * Fintype.card (Pl d)) := by positivity
        have : 0 ≤ B * (2 * J * Fintype.card (Pl d)) * nE γ.1 := by positivity
        nlinarith
      linarith)
  rw [norm_one, one_mul] at h
  exact h

/-- exponential of a jet of norm at most C, its constant term kept apart -/
theorem exp_nm {α : Type} [Fintype α] [Wt α] {X : Jet α} {C : ℝ} (hC : 1 ≤ C) (h : X.nm ≤ C) :
    (FH.C86Z.expJ X).nm ≤ Real.exp (Jet.zeroProbe X).re * (3 * Real.exp 1 * C^4) := by
  have e1 : FH.C86Z.expJ X = Jet.base (Complex.exp (Jet.zeroProbe X)) * FH.C86Z.expJ (FH.C86Z.tailJ X) := by
    have z : Jet.zeroProbe (FH.C86Z.tailJ X) = 0 := by unfold FH.C86Z.tailJ; rw [map_sub, Jet.zeroProbe_base, sub_self]
    have t : FH.C86Z.tailJ (FH.C86Z.tailJ X) = FH.C86Z.tailJ X := by
      conv_lhs => unfold FH.C86Z.tailJ
      rw [show (X - Jet.base (Jet.zeroProbe X)) = FH.C86Z.tailJ X from rfl, z, show (Jet.base 0 : Jet α) = 0 from map_zero Jet.scalar, sub_zero]
    unfold FH.C86Z.expJ
    rw [z, t, Complex.exp_zero, show (Jet.base 1 : Jet α) = 1 from map_one Jet.scalar, one_mul]
  have tz : (FH.C86Z.tailJ X) FH.W13.Slot.vacant = 0 := by
    show Jet.zeroProbe (FH.C86Z.tailJ X) = 0
    unfold FH.C86Z.tailJ; rw [map_sub, Jet.zeroProbe_base, sub_self]
  have tn : (FH.C86Z.tailJ X).nm ≤ C := by
    refine le_trans (le_of_eq ?_) ((Jet.nm_part X).trans h)
    rfl
  have k := affine_bound (ι := Empty) hC (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (FH.C86Z.tailJ X) (fun e => e.elim) tz (by simp; linarith) tn
  rw [Fintype.prod_empty, one_mul] at k
  rw [e1]
  refine (Jet.nm_mul _ _).trans ?_
  rw [Jet.nm_base, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left k (Real.exp_pos _).le

#print axioms moves
#print axioms whole_nm
#print axioms exp_nm
end FH.W13.L.Phys
