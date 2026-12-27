/-
group B of H.13 (modules C86*) of H.13: final statements for H.8(a), H.8(b) and the z probes of H.4,
for the actual torus family init = famC (F0B ...) and the actual prefTB.

Two hypotheses remain in the conclusions below.
* `Earlier` (C86P_Region): the zero-rate stage estimates. CONDITIONAL. The
  theorem `FH.C86P.Physical.region` derives it from CstB6, CstLC, LCbrS and
  (LC) at the earlier stages (`CY.Assured`). LCbrS is the open field `lcb`
  of Assertions8 (through `FH.CN.lcb_iff_c12`).
* `FH.W13.Interface.Moments`, the integrability of the probed trial formula.
  INPUT in group A of H.13 (modules W13_*, W13L_*) (it is the first clause of its H.6). It is used for the
  probes named in each statement; `pair_probes` checks the normalization
  `Probes` with B = 2 for those of H.8(b).
-/
import FH.C86P_Exact
import FH.C86Z_Prefix
import FH.C86P_Region
import FH.W13_Interface

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86F.Physical (times ordSlope verSlope pick Aux input_fits start_fits window flowJ flow_mass)
open FH.C86P.Physical (Earlier PairMoments Lists two two_mem part micro)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

local notation "𝔽" => C86Z.Physical.init b ε P hor d J c.κ

theorem scalar (h : Earlier b ε P hor d J c R₀ A N) : ScalarPrefix 𝔽 c R₀ N 0 :=
  fun j hj => scalar_of_single (c := R6.CN.thin c A) (h j hj)

theorem lists (h : Earlier b ε P hor d J c R₀ A N) : Lists c R₀ 𝔽 N :=
  Physical.lists_of_scalar (scalar h)

/-! ### the probes of H.8(b) -/

variable {T E : Type} [Fintype T] [Fintype E]

/-- No other probe. -/
def noOrd (d : ℕ) [NeZero d] : ℝ → Ac d → Empty → ℂ := fun _ _ e => e.elim
def noVer (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] : ℝ → (Ysy b ε hor d).V → Empty → ℂ :=
  fun _ _ e => e.elim

theorem window_meas (k : ℕ) (r : ℝ) (a : ℝ) :
    Measurable fun u : ℝ => (Complex.I * ((if window k r u then a else 0 : ℝ) : ℂ)) := by
  have h : MeasurableSet {u : ℝ | window k r u} := measurableSet_Ioc
  exact measurable_const.mul (Complex.measurable_ofReal.comp (Measurable.ite h measurable_const measurable_const))

omit [NeZero J] in
/-- The two density samples and the two z windows satisfy group A of H.13 (modules W13_*, W13L_*)'s
normalization with the absolute constant 2. -/
theorem pair_probes (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (h₂ : 2 ≤ d) (k : ℕ) (hk : k < J)
    {s : Bool → ℝ} (hs : ∀ r, 0 ≤ s r ∧ s r ≤ 1) :
    Interface.Probes b ε hor d J (times k hk s hs) (ordSlope k s (noOrd d))
      (verSlope b ε hor h₂ k s (noVer b ε hor d)) 2 := by
  have hf (v : (Ysy b ε hor d).V) : ‖C86Z.Physical.factor b ε hor d 0 v‖ ≤ 1 := by
    unfold C86Z.Physical.factor; split <;> simp
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l I a _ _
    have h (u : ℝ) : ‖((I.indicator (fun _ => a) u : ℝ) : ℂ)‖ ≤ |a| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hu : u ∈ I <;> simp [hu]
    refine (Finset.sum_le_sum fun r _ => h _).trans (le_of_eq ?_)
    simp
  · intro Ω _ f hf _ t
    exact Complex.measurable_ofReal.comp (hf.comp (measurable_id.prodMk measurable_const))
  · intro u a
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Empty), Finset.sum_empty, add_zero,
      Fintype.sum_prod_type]
    have h (r : Bool) : ∑ e, ‖ordSlope (E := Empty) k s (noOrd d) u a (.inl (r,e))‖ ≤ 1 := by
      refine (Finset.sum_le_sum fun e _ => ?_).trans (C86B.move_mass a)
      simp only [ordSlope, Sum.elim_inl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      split
      · exact le_rfl
      · simp
    refine (Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_)
    simp
  · rintro a (⟨r,e⟩ | e)
    · exact window_meas k (s r) _
    · exact e.elim
  · intro u v
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Empty), Finset.sum_empty, add_zero,
      Fintype.sum_prod_type]
    have h (r : Bool) : ∑ e, ‖verSlope (E := Empty) b ε hor h₂ k s (noVer b ε hor d) u v (.inl (r,e))‖ ≤
        (v.1.deg : ℝ) / 2 := by
      refine (Finset.sum_le_sum fun e _ => ?_).trans (flow_mass hD b ε hor h₂ v)
      simp only [verSlope, Sum.elim_inl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hf v)).trans ?_
      split
      · exact le_rfl
      · simp
    refine (Finset.sum_le_sum fun r _ => h r).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) v.1.deg]
  · rintro v (⟨r,e⟩ | e)
    · exact measurable_const.mul (window_meas k (s r) _)
    · exact e.elim

/-- H.6 of group A of H.13 (modules W13_*, W13L_*) supplies the input of H.8(b). -/
theorem pair_moments (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J)
    (h : ∀ (r : Readout J Bool) (ρ : ℝ → Ac d → Aux Bool d Empty → ℂ)
      (τ : ℝ → (Ysy b ε hor d).V → Aux Bool d Empty → ℂ),
      Interface.Probes b ε hor d J r ρ τ 2 → Interface.Moments b ε P hor d J c R₀ r ρ τ N) :
    PairMoments b ε P hor d J c.κ c R₀ N h₂ k hk (noOrd d) (noVer b ε hor d) :=
  fun _ _ hs hst ht => h _ _ _ (pair_probes hD b ε hor h₂ k hk (two_mem hs hst ht))

/-! ### reading the jets: the primitives are real, C = -i W_z -/

section read
variable (i : Fin 4) (k : ℕ) (hk : k < J) (s : T → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h₂ : 2 ≤ d)

theorem jet_fits (hD : D.Good) (pk : (stage c R₀ 𝔽 N).1.ι → Prop) (γ : HB d J) (G) (t : T) (x) :
    Fits (pick (E := E) i t (s t) x)
      (fibre (C86Z.Physical.torus b ε P hor d J c.κ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) c R₀ N 0).pot pk γ G)
      (realFibre (Cube.run c R₀ (micro d J P hor k) (C86P.Physical.init b ε P hor d J c.κ h₂ k) N).old pk γ G) :=
  (stage_fits (input_fits i k hk s hs ρ t _ _ (fun _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
    (start_fits i k hk s hs τ h₂ hD t _ _ (fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) x)
    c R₀ N).1.fibre pk γ G

/-- The v derivative is the real number B at the sampled time. No
integrability is used, and other probes and samples do not enter. -/
theorem read_density (hD : D.Good) (pk) (γ : HB d J) (G) (t : T) (x : HI.Site d) :
    singletonCF i (C86Z.density t (vP d x))
      (fibre (C86Z.Physical.torus b ε P hor d J c.κ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) c R₀ N 0).pot pk γ G) =
      ((part b ε P hor d J c.κ c R₀ N h₂ k pk γ G).1 x (s t) : ℂ) :=
  (jet_fits i k hk s hs ρ τ h₂ hD pk γ G t (.inl x)).leg

/-- The z derivative over (k, k + s t] is i times a real number. -/
theorem read_current (hD : D.Good) (pk) (γ : HB d J) (G) (t : T) (e : Link d) :
    singletonCF i (.inr (.inl (t,e)))
      (fibre (C86Z.Physical.torus b ε P hor d J c.κ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) c R₀ N 0).pot pk γ G) =
      Complex.I * ((part b ε P hor d J c.κ c R₀ N h₂ k pk γ G).2 e (s t) : ℂ) :=
  (jet_fits i k hk s hs ρ τ h₂ hD pk γ G t (.inr e)).leg
end read

/-! ### H.8(a) -/

section H8a
open FHG hiding Fld C17
variable {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}

/-- H.8(a) for the actual prefix function Φ_X at stage N, every history and
marker set, every slot and every finite probe family, through order four. -/
theorem H8a (hD : D.Good) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b q.ε hor d).V → E → ℂ)
    (h : Earlier b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ A N)
    (hm : Interface.Moments b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ r ρ τ N)
    (X h' mk) (t : T) (S : Finset (Fin 4)) (a : Fin 4 → C86Z.Coord T (Pl d) E) (i : Fin 4) (hi : i ∈ S) :
    ∑ x, C86Z.Physical.prefJet b cst F q μ m hor d J r ρ τ N 0 X h' mk
      (fun j => if j ∈ S then some (if j = i then C86Z.density t x else a j) else none) = 0 :=
  (C86Z.Physical.H8a_pref hD (scalar h) hm 0 X h' mk).2 t S a i hi

/-- At zero probes the jet is the actual prefTB. -/
theorem jet_is_pref (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b q.ε hor d).V → E → ℂ) (X h' mk) :
    (Jet.zeroProbe (C86Z.Physical.prefJet b cst F q μ m hor d J r ρ τ N 0 X h' mk)).re =
      R6.prefTB D b cst F q μ m d J N (C86Z.Physical.origin hor) 0 X h' mk :=
  C86Z.Physical.project_pref b cst F q μ m hor d J r ρ τ N X h' mk

end H8a

/-! ### H.8(b) -/

/-- (H11) for the correction of any set of supports, for every history and
marker set and all s ≤ t of the cell at once. -/
theorem H8b_fibre (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J)
    {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : Earlier b ε P hor d J c R₀ A N) (hm : PairMoments b ε P hor d J c.κ c R₀ N h₂ k hk ρ τ)
    (pk) (γ : HB d J) (G) : Conserves Link.fst Link.snd (part b ε P hor d J c.κ c R₀ N h₂ k pk γ G) :=
  Physical.part_conserves (hk := hk) (ρ := ρ) (τ := τ) hD h.regular (lists h) hm pk γ G

/-- The first derivatives of W in (H10): the bare closed word and the
potential of group A of H.13 (modules W13_*, W13L_*)'s `effJ`, i.e. of all supports which meet the torus. -/
def core (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst)
    (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) (k : ℕ) (γ : HB d J) : Kernels (HI.Site d) (Link d) :=
  Physical.frame γ.1 k + part b ε P hor d J c.κ c R₀ N h₂ k
    (fun a => ¬ Disjoint ((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a) Finset.univ) γ ∅

/-- (H11) for W, on one set of full measure for all rows and times. The
exceptional set is that of the words which are not closed or not live. -/
theorem H8b (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J)
    {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : Earlier b ε P hor d J c R₀ A N) (hm : PairMoments b ε P hor d J c.κ c R₀ N h₂ k hk ρ τ)
    {ν : Measure (HB d J)} (hν : ν ≪ muB P J 0 ∅) :
    ∀ᵐ γ ∂ν, Conserves Link.fst Link.snd (core b ε P hor d J c R₀ N h₂ k γ) := by
  filter_upwards [Physical.live_tilt P hν] with γ hγ
  exact (Physical.frame_conserves h₂ γ.2 hγ k).add (H8b_fibre hD h₂ hk h hm _ γ ∅)

/-! ### the same primitives in the probed path law of group A of H.13 (modules W13_*, W13L_*) -/

section law
variable (i : Fin 4) (k : ℕ) (hk : k < J) (s : T → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h₂ : 2 ≤ d)

theorem whole_fits (γ : HB d J) (t : T) (x) :
    Fits (pick (E := E) i t (s t) x) (Interface.wholeJ d J (times k hk s hs) (ordSlope k s ρ) γ)
      (First.weight 1 (Physical.frame γ.1 k)) := by
  refine FactorLeg.fits ?_ (by unfold Interface.wholeJ; rw [zero_path]; simp)
  rcases x with x | e
  · exact FactorLeg.density i t (vP d x) _ _ _ _
  · have hs' : (Physical.frame γ.1 k).2 e (s t) =
        ∑ j, if window k (s t) (γ.1.2 j) then C86B.move (γ.1.1.2.2 j) e else 0 := by
      change (∑ j, if (k : ℝ) < γ.1.2 j ∧ γ.1.2 j ≤ k + s t then C86B.move (γ.1.1.2.2 j) e else 0) = _
      unfold window
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    change FactorLeg i _ _ (Complex.I * (((Physical.frame γ.1 k).2 e (s t) : ℝ) : ℂ))
    rw [hs']
    unfold Interface.wholeJ
    refine FactorLeg.current i _ _ _ _ _ _ ?_
    intro j
    generalize γ.1.1.2.2 j = a
    rcases a with a | a
    · rw [one_mul]; rfl
    · change (0 : ℂ) = _
      simp [C86B.move]

/-- The first derivative of the integrand of `effJ` is its value times B, or
times i C. So `core` is what group A of H.13 (modules W13_*, W13L_*)'s law calls W_v and -i W_z. -/
theorem effJ_leg (hD : D.Good) (γ : HB d J) (t : T) (x) :
    singletonCF (pick (E := E) i t (s t) x).i (pick (E := E) i t (s t) x).a
      (Interface.wholeJ d J (times k hk s hs) (ordSlope k s ρ) γ *
        expJ ((Interface.potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
          (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅)) =
      Jet.zeroProbe (Interface.wholeJ d J (times k hk s hs) (ordSlope k s ρ) γ *
        expJ ((Interface.potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
          (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅)) *
      (pick (E := E) i t (s t) x).value (core b ε P hor d J c R₀ N h₂ k γ) := by
  have hw := whole_fits (d := d) (J := J) i k hk s hs ρ γ t x
  have hp := jet_fits (N := N) (P := P) (c := c) (R₀ := R₀) i k hk s hs ρ τ h₂ hD
    (fun a => ¬ Disjoint ((stage c R₀ 𝔽 N).1.sup a) Finset.univ) γ ∅ t x
  have he : (Interface.potN b ε P hor d J c R₀ (times k hk s hs) (ordSlope k s ρ)
      (verSlope b ε hor h₂ k s τ) N).on Finset.univ γ ∅ =
      fibre (C86Z.Physical.torus b ε P hor d J c.κ (times k hk s hs) (ordSlope k s ρ)
        (verSlope b ε hor h₂ k s τ) c R₀ N 0).pot
        (fun a => ¬ Disjoint ((stage c R₀ 𝔽 N).1.sup a) Finset.univ) γ ∅ := by
    unfold PotJ.on fibre PotJ.read
    congr 1
    funext a
    by_cases hd : Disjoint ((stage c R₀ 𝔽 N).1.sup a) Finset.univ
    · rw [if_pos hd, if_neg (not_not_intro hd)]
    · rw [if_neg hd, if_pos hd]
  rw [he]
  have hf := hw.mul hp.exp
  rw [hf.leg, hf.base]
  simp only [First.dir_mul, First.base_weight, First.dir_weight, First.base_exp, First.dir_exp,
    First.base_mul, one_smul, one_mul, core, Pick.value_add, Pick.value_smul, part]
  ring

end law

/-! ### H.8(b) on the actual prefix function -/

section pref
open FHG hiding Fld C17
variable {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}

/-- (H11) for the actual Φ_X, read as v and z derivatives of its jet at any
two of the sampled times. The cell k is that of the chart in which `prefTB`
places X. -/
theorem H8b_pref (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J) (i : Fin 4)
    (s : T → ℝ) (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1)
    {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b q.ε hor d).V → E → ℂ}
    (h : Earlier b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ A N)
    (hm : PairMoments b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ (cq cst F q) q.R₀ N h₂ k hk ρ τ)
    (X h' mk) (t₀ t₁ : T) (ht : s t₀ ≤ s t₁) (g : HI.Site d → ℝ) :
    let W := C86Z.Physical.prefJet b cst F q μ m hor d J (times k hk s hs) (ordSlope k s ρ)
      (verSlope b q.ε hor h₂ k s τ) N 0 X h' mk
    ∑ x, (g x : ℂ) * (singletonCF i (C86Z.density t₁ (vP d x)) W - singletonCF i (C86Z.density t₀ (vP d x)) W) =
      ∑ e : Link d, ((g e.snd - g e.fst : ℝ) : ℂ) *
        (-Complex.I * (singletonCF i (.inr (.inl (t₁,e))) W - singletonCF i (.inr (.inl (t₀,e))) W)) := by
  have hz : ∀ a : C86Z.Coord T (Pl d) (Aux T d E), singletonCF i a 0 = 0 := fun _ => rfl
  have key : ∀ a a' c : ℂ, c * (a - a') = c * (-Complex.I * (Complex.I * a - Complex.I * a')) := by
    intro a a' c
    linear_combination (c * (a - a')) * Complex.I_sq
  intro W
  change ∑ x, (g x : ℂ) * (singletonCF i _ (C86Z.Physical.prefJet b cst F q μ m hor d J (times k hk s hs)
    (ordSlope k s ρ) (verSlope b q.ε hor h₂ k s τ) N 0 X h' mk) - _) = _
  unfold W C86Z.Physical.prefJet
  split
  · simp only [hz, sub_zero, mul_zero, Finset.sum_const_zero]
  split
  · unfold C86Z.Physical.valJet
    split
    next w =>
      simp only [read_density i k hk s hs ρ τ h₂ hD, read_current i k hk s hs ρ τ h₂ hD]
      have hc := H8b_fibre hD h₂ hk h hm
        (fun a => hul (d := d) (J := J) ((R6.stB D b cst F q μ m d J hor 0 N).1.sup a) = img d J X)
        w.choose (R6.mrX d J (FH.shiftCells (sA d X) (sT J X) X) (R6.mkS (sA d X) (sT J X) mk))
        g (s t₀) (s t₁) (hs t₀).1 ht (hs t₁).2
      have hc' := congrArg (Complex.ofReal) (sub_eq_zero.mp hc)
      push_cast at hc' ⊢
      refine hc'.trans (Finset.sum_congr rfl fun e _ => ?_)
      exact key _ _ _
    next => simp only [hz, sub_zero, mul_zero, Finset.sum_const_zero]
  · simp only [hz, sub_zero, mul_zero, Finset.sum_const_zero]

end pref

/-- group A of H.13 (modules W13_*, W13L_*)'s law is absolutely continuous, whatever its normalization. -/
theorem law_ac : Interface.law b ε P hor d J c R₀ N ≪ muB P J 0 ∅ :=
  withDensity_absolutelyContinuous _ _

open FH.Q84M

/-- The input of H18. The path is described only by its law and by its
primitives B and C on the cell k. -/
theorem time_input (hD : D.Good) (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J)
    {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : Earlier b ε P hor d J c R₀ A N) (hm : PairMoments b ε P hor d J c.κ c R₀ N h₂ k hk ρ τ)
    {Q : HR.Path d} (read : Q.Ω → HB d J)
    (hν : Measure.QuasiMeasurePreserving read Q.ℙ (Interface.law b ε P hor d J c R₀ N))
    (hB : ∀ᵐ ω ∂Q.ℙ, ∀ x t, 0 ≤ t → t ≤ 1 → Q.B x k t ω = (core b ε P hor d J c R₀ N h₂ k (read ω)).1 x t)
    (hC : ∀ᵐ ω ∂Q.ℙ, ∀ e t, 0 ≤ t → t ≤ 1 → Q.C e k t ω = (core b ε P hor d J c R₀ N h₂ k (read ω)).2 e t) :
    TimeInput Q k := by
  refine Or.inl (simultaneous_of_conserves ?_)
  filter_upwards [hν.ae (H8b hD h₂ hk h hm law_ac),hB,hC] with ω h0 h1 h2
  exact h0.congr fun t ht ht' => ⟨fun x => (h1 x t ht ht').symm, fun e => (h2 e t ht ht').symm⟩

#print axioms whole_fits
#print axioms effJ_leg
#print axioms H8b_pref
#print axioms scalar
#print axioms pair_probes
#print axioms pair_moments
#print axioms read_density
#print axioms read_current
#print axioms H8a
#print axioms jet_is_pref
#print axioms H8b_fibre
#print axioms H8b
#print axioms time_input
end FH.C86
