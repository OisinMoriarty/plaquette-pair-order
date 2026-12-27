/-
I1_Comb. A sum of coefficients over sample times is ONE coefficient.
`comb_eq`: Σ l, g l • val[sample at u l in slot i] = val[Σ l, g l • sample (u l)],
for any finite number of samples; the threshold does not see that number.
`comb1_probe`: the probe constant of the combination is the largest partial
sum of g over an interval of times.
-/
import FH.I1_Lin
import FH.I6_Rep
import FH.V84K_Need

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.CY FH.V84K
open FH.V84R (nm)
open FH.I6 (comb comb_ind comb_meas)

variable {J : ℕ}
/-- two readout families side by side -/
def rsum {T T' : Type} (r : Readout J T) (r' : Readout J T') : Readout J (T ⊕ T') where
  read := Sum.elim r.read r'.read
  congr t := by cases t with | inl t => exact r.congr t | inr t => exact r'.congr t
  zero t := by cases t with | inl t => exact r.zero t | inr t => exact r'.zero t
  add t := by cases t with | inl t => exact r.add t | inr t => exact r'.add t

/-- one sample -/
def one (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) : Readout J Unit := Readout.sample (fun _ => u) fun _ => hu
/-- one combination of samples -/
def comb1 {L : Type} [Fintype L] (g u : L → ℝ) (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J) : Readout J Unit :=
  comb J (fun _ => g) (fun _ => u) fun _ => hu

section big
variable {T L : Type} [Fintype L] (r : Readout J T) (η : ℝ) (g u : L → ℝ) (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J)
/-- weights of the auxiliary family -/
def gw : L ⊕ Unit → L → ℝ
  | .inl l, l' => if l' = l then η * g l else 0
  | .inr _, l' => -(η * g l')
def big : Readout J (T ⊕ (L ⊕ Unit)) := rsum r (comb J (gw η g) (fun _ => u) fun _ => hu)

theorem big_l (l : L) (F : ℝ → ℝ) : (big r η g u hu).read (.inr (.inl l)) F = ((η * g l : ℝ) : ℂ) * ((F (u l) : ℝ) : ℂ) := by
  change ((∑ l', gw η g (.inl l) l' * F (u l') : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  simp [gw]
theorem big_r (F : ℝ → ℝ) : (big r η g u hu).read (.inr (.inr ())) F = ((-η : ℝ) : ℂ) * (comb1 g u hu).read () F := by
  change ((∑ l', gw η g (.inr ()) l' * F (u l') : ℝ) : ℂ) = _ * ((∑ l', g l' * F (u l') : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by simp only [gw]; ring
theorem big_rel (F : ℝ → ℝ) : ∑ s : L ⊕ Unit, (big r η g u hu).read (.inr s) F = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [big_l, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, big_r]
  change _ + _ * ((∑ l', g l' * F (u l') : ℝ) : ℂ) = 0
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun l _ => by ring

theorem big_ind (h0 : 0 ≤ η) (I : Set ℝ) (a : ℝ) :
    ∑ s : L ⊕ Unit, ‖(big r η g u hu).read (.inr s) (I.indicator fun _ => a)‖ ≤ (2 * (η * ∑ l, |g l|)) * |a| := by
  rw [Fintype.sum_sum_type]
  have ind (l : L) : |I.indicator (fun _ => a) (u l)| ≤ |a| := by
    rw [Set.indicator_apply]; split_ifs <;> simp
  have e1 : ∑ l, ‖(big r η g u hu).read (.inr (.inl l)) (I.indicator fun _ => a)‖ ≤ (η * ∑ l, |g l|) * |a| := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [big_l, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (ind l) (by positivity)
  have e2 : ‖(big r η g u hu).read (.inr (.inr ())) (I.indicator fun _ => a)‖ ≤ (η * ∑ l, |g l|) * |a| := by
    rw [big_r]
    change ‖_ * ((∑ l', g l' * _ : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg h0, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)) h0
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ind l) (abs_nonneg _)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  linarith
end big

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E L : Type} [Fintype T] [Fintype E] [Fintype L]
  {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the conditions for a family r of densities beside the events (ρ,τ) -/
structure Side (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (C : ℝ) : Prop where
  ev : Interface.Probes b ε hor d J (Readout.sample (fun e : Empty => e.elim) (fun e => e.elim)) ρ τ 8
  read : ∀ (k : ℕ) (I : Set ℝ) (a : ℝ), I.OrdConnected → I ⊆ Set.Icc (k:ℝ) (k+1) → ∑ t, ‖r.read t (I.indicator fun _ => a)‖ ≤ C * |a|
  readm : ∀ {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ), Measurable (Function.uncurry f) → (∀ ω u, |f ω u| ≤ 6) →
    ∀ t, Measurable fun ω => r.read t (f ω)

theorem Side.probes {C : ℝ} (h : Side b ε hor d J r ρ τ C) (hC : C ≤ 8) : Interface.Probes b ε hor d J r ρ τ 8 :=
  ⟨by norm_num, fun k I a h1 h2 => (h.read k I a h1 h2).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _)), h.readm,
    h.ev.ord, h.ev.ordm, h.ev.vert, h.ev.vertm⟩

theorem Side.sum {T' : Type} [Fintype T'] {r' : Readout J T'} {C C' : ℝ} (h : Side b ε hor d J r ρ τ C) (h' : Side b ε hor d J r' ρ τ C') :
    Side b ε hor d J (rsum r r') ρ τ (C + C') := by
  refine ⟨h.ev, fun k I a h1 h2 => ?_, fun f hf hb t => ?_⟩
  · rw [Fintype.sum_sum_type, add_mul]
    exact add_le_add (h.read k I a h1 h2) (h'.read k I a h1 h2)
  · cases t with
    | inl t => exact h.readm f hf hb t
    | inr t => exact h'.readm f hf hb t

/-- the probe constant of a combination -/
theorem comb1_side (hev : Interface.Probes b ε hor d J (Readout.sample (fun e : Empty => e.elim) (fun e => e.elim)) ρ τ 8)
    {g u : L → ℝ} {hu : ∀ l, 0 ≤ u l ∧ u l ≤ J} {C : ℝ}
    (h : ∀ I : Set ℝ, I.OrdConnected → |∑ l, if u l ∈ I then g l else 0| ≤ C) : Side b ε hor d J (comb1 g u hu) ρ τ C :=
  ⟨hev, fun k I a h1 _ => by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact (comb_ind (fun _ : Unit => g) (fun _ => u) (fun _ => hu) () I a).le.trans (mul_le_mul_of_nonneg_right (h I h1) (abs_nonneg _)),
   fun f hf _ t => comb_meas _ _ _ f hf t⟩

theorem one_side (hev : Interface.Probes b ε hor d J (Readout.sample (fun e : Empty => e.elim) (fun e => e.elim)) ρ τ 8)
    (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) : Side b ε hor d J (one u hu) ρ τ 1 := by
  refine ⟨hev, fun k I a _ _ => ?_, fun f hf _ t => ?_⟩
  · simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
    change ‖((I.indicator (fun _ => a) u : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> simp
  · exact Complex.measurable_ofReal.comp (hf.comp (measurable_id.prodMk measurable_const))

theorem wt_inl {z : T ⊕ L → ℂ} (hz : ∀ t, z (.inl t) = 1) (v : Slot (Coord T (Pl d) E)) :
    wt (dw z) (ren (nm (X := Pl d) (Sum.inl : T → T ⊕ L) (id : E → E)) v) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold ren
  cases v i with
  | none => rfl
  | some x => rcases x with ⟨t,x⟩ | e <;> [exact hz t; rfl]

theorem ren_ren {α β γ : Type} (f : α → β) (g : β → γ) (v : Slot α) : ren g (ren f v) = ren (g ∘ f) v := by
  funext i; simp [ren]
theorem ren_up {α β : Type} (f : α → β) (v : Slot α) (i : Fin 4) (a : α) : ren f (update v i (some a)) = update (ren f v) i (some (f a)) := by
  funext j; by_cases h : j = i
  · subst h; simp [ren]
  · simp [ren, h]

/-- the coefficient of the function a for the family r beside one further density -/
def cf (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (c : Cst) (R₀ : ℝ) (N : ℕ) (r : Readout J T) (r1 : Readout J Unit) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (ω : HB d J) (G : ML (pmC d J P hor)) (v : Slot (Coord T (Pl d) E)) (i : Fin 4) (x : Pl d) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (rsum r r1) ρ τ N).val a ω G (update (ren (nm Sum.inl id) v) i (some (.inl (.inr (), x))))

/-- **a sum over sample times is one coefficient** -/
theorem comb_eq (h : Relates 8 b ε P hor d J c R₀ N) {C : ℝ} (hs : Side b ε hor d J r ρ τ C) (hC : C ≤ 6)
    (g u : L → ℝ) (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J) (a) {ω : HB d J} (hω : ω ∈ Tz d J) (G) (v : Slot (Coord T (Pl d) E)) (i : Fin 4) (hi : v i = none) (x : Pl d) :
    ∑ l, (g l : ℂ) * cf b ε P hor c R₀ N r (one (u l) (hu l)) ρ τ a ω G v i x = cf b ε P hor c R₀ N r (comb1 g u hu) ρ τ a ω G v i x := by
  set s := ∑ l, |g l| with hs'
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η : ℝ := 1 / (1 + s)
  have η0 : 0 < η := by positivity
  have ηs : η * s ≤ 1 := by simp only [η]; rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have pb : Interface.Probes b ε hor d J (big r η g u hu) ρ τ 8 := by
    refine ⟨by norm_num, fun k I y h1 h2 => ?_, fun f hf hb t => ?_, hs.ev.ord, hs.ev.ordm, hs.ev.vert, hs.ev.vertm⟩
    · rw [Fintype.sum_sum_type]
      have e1 := hs.read k I y h1 h2
      have e2 := big_ind r η g u hu η0.le I y
      have e3 : (2 * (η * s)) * |y| ≤ 2 * |y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have e4 : C * |y| ≤ 6 * |y| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
      calc _ ≤ C * |y| + (2 * (η * s)) * |y| := add_le_add e1 e2
        _ ≤ _ := by linarith
    · cases t with
      | inl t => exact hs.readm f hf hb t
      | inr t => exact comb_meas (gw η g) (fun _ => u) (fun _ => hu) f hf t
  let A := (Interface.potN b ε P hor d J c R₀ (big r η g u hu) ρ τ N).val a ω G
  let w : Slot (Coord (T ⊕ (L ⊕ Unit)) (Pl d) E) := ren (nm (X := Pl d) (Sum.inl : T → T ⊕ (L ⊕ Unit)) (id : E → E)) v
  have key := (h (T ⊕ (L ⊕ Unit)) E (L ⊕ Unit) (big r η g u hu) ρ τ pb Sum.inr (big_rel r η g u hu) a ω hω G x).leg w i
  rw [Fintype.sum_sum_type] at key
  have tr (r1 : Readout J Unit) (l : L ⊕ Unit) (y : ℂ) (hr : ∀ F, (big r η g u hu).read (.inr l) F = y * r1.read () F) :
      A (update w i (some (.inl (.inr l, x)))) = y * cf b ε P hor c R₀ N r r1 ρ τ a ω G v i x := by
    let z : T ⊕ Unit → ℂ := Sum.elim (fun _ => 1) (fun _ => y)
    let aa : T ⊕ Unit → T ⊕ (L ⊕ Unit) := Sum.map id fun _ => l
    have sw : SubW (rsum r r1) ρ τ (big r η g u hu) ρ τ aa id z := by
      refine ⟨fun t F => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      rcases t with t | t
      · exact (one_mul _).symm
      · exact hr F
    have q := rs_pot (P := P) (c := c) (R₀ := R₀) sw N a ω G (update (ren (nm Sum.inl id) v) i (some (.inl (.inr (), x))))
    rw [wt_update _ _ (by simp [ren, hi]), wt_inl (fun _ => rfl), ren_up, ren_ren, mul_one] at q
    have e : (nm (X := Pl d) aa (id : E → E)) ∘ nm (Sum.inl : T → T ⊕ Unit) id = nm Sum.inl id := by
      funext y; rcases y with ⟨t,y⟩ | e <;> rfl
    rw [e] at q
    exact q
  have k1 (l : L) := tr (one (u l) (hu l)) (.inl l) _ (big_l r η g u hu l)
  have k2 := tr (comb1 g u hu) (.inr ()) _ (big_r r η g u hu)
  have k3 : ∑ l, (((η * g l : ℝ) : ℂ) * cf b ε P hor c R₀ N r (one (u l) (hu l)) ρ τ a ω G v i x) +
      ((-η : ℝ) : ℂ) * cf b ε P hor c R₀ N r (comb1 g u hu) ρ τ a ω G v i x = 0 := by
    rw [← k2, ← Finset.sum_congr rfl fun l _ => k1 l]
    simpa using key
  have k4 : (η : ℂ) * (∑ l, (g l : ℂ) * cf b ε P hor c R₀ N r (one (u l) (hu l)) ρ τ a ω G v i x - cf b ε P hor c R₀ N r (comb1 g u hu) ρ τ a ω G v i x) = 0 := by
    rw [mul_sub, Finset.mul_sum, ← k3, sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by push_cast; ring
    · push_cast; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 k4).resolve_left (Complex.ofReal_ne_zero.2 η0.ne'))
end FH.I1
#print axioms FH.I1.comb_eq
