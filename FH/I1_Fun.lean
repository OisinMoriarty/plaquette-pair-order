/-
I1_Fun. One function of the potential, contracted with weights over the sample
times of its density slots, at a retained history:
* `ev_den`   one event slot, one density slot: Σ_k ‖Σ_l g l • val(k,l)‖ ≤ b • F α;
* `den_den`  two density slots: ‖Σ_k Σ_l g k • g' l • val(k,l)‖ ≤ b • b' • F α.
b bounds the partial sums of g over the times in an interval. The number of
sample times and of events does not enter.
-/
import FH.I1_Comb

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.CY FH.V84K
open FH.V84R (nm)

/-- g has partial sums at most b over the times in an interval -/
def Part {L : Type} [Fintype L] (g u : L → ℝ) (b : ℝ) : Prop := ∀ I : Set ℝ, I.OrdConnected → |∑ l, if u l ∈ I then g l else 0| ≤ b

section part
variable {L : Type} [Fintype L] {g u : L → ℝ} {b : ℝ}
theorem Part.nonneg (h : Part g u b) : 0 ≤ b := (abs_nonneg _).trans (h ∅ Set.ordConnected_empty)
theorem Part.zero (h : Part g u 0) (y : L → ℂ) (hy : ∀ l l', u l = u l' → y l = y l') : ∑ l, (g l : ℂ) * y l = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image u) (g := u) fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)]
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain ⟨l0,-,rfl⟩ := Finset.mem_image.1 hs
  have e := abs_nonpos_iff.1 (h {u l0} Set.ordConnected_singleton)
  rw [Finset.sum_congr rfl fun l hl => by rw [hy l l0 (Finset.mem_filter.1 hl).2], ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_filter]
  simp only [Set.mem_singleton_iff] at e
  rw [e]; simp
theorem Part.div (h : Part g u b) (hb : 0 < b) : Part (fun l => g l / b) u 1 := fun I hI => by
  have e : ∑ l, (if u l ∈ I then g l / b else 0) = (∑ l, if u l ∈ I then g l else 0) / b := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
  rw [e, abs_div, abs_of_pos hb, div_le_one hb]; exact h I hI
end part

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {T E L L' : Type} [Fintype T] [Fintype E] [Fintype L] [Fintype L']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- no densities -/
def none0 (J : ℕ) : Readout J Empty := Readout.sample (fun e : Empty => e.elim) (fun e => e.elim)

abbrev Ev (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  Interface.Probes b ε hor d J (none0 J) ρ τ 8

theorem none_side (h : Ev b ε hor d J ρ τ) : Side b ε hor d J (none0 J) ρ τ 0 := ⟨h, fun k I a _ _ => by simp, h.readm⟩

/-- reading a coefficient in a larger family -/
theorem val_cf {T' : Type} [Fintype T'] {R : Readout J T'} {r : Readout J T} {r1 : Readout J Unit} (a0 : T → T') (t : T')
    (h0 : ∀ s F, R.read (a0 s) F = r.read s F) (h1 : ∀ F, R.read t F = r1.read () F) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (ω : HB d J) (G : ML (pmC d J P hor)) (v : Slot (Coord T (Pl d) E)) (i : Fin 4) (x : Pl d) :
    (Interface.potN b ε P hor d J c R₀ R ρ τ N).val a ω G (update (ren (nm a0 id) v) i (some (.inl (t,x)))) =
      cf b ε P hor c R₀ N r r1 ρ τ a ω G v i x := by
  have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) (rsum r r1) ρ τ R ρ τ (Sum.elim a0 fun _ => t) id := by
    refine ⟨fun s F => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    rcases s with s | s
    · exact h0 s F
    · exact h1 F
  refine Eq.trans ?_ (FH.V84R.re_pot (P := P) (c := c) (R₀ := R₀) hs N a ω G (update (ren (nm Sum.inl id) v) i (some (.inl (.inr (), x)))))
  congr 1
  change _ = ren (nm (Sum.elim a0 fun _ => t) id) _
  rw [ren_up, ren_ren]
  congr 1
  congr 1
  funext y; rcases y with ⟨s,y⟩ | e <;> rfl

theorem cf_time (r : Readout J T) {u u' : ℝ} (hu hu') (h : u = u') (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (ω : HB d J) (G : ML (pmC d J P hor)) (v) (i) (x) :
    cf b ε P hor c R₀ N r (one u hu) ρ τ a ω G v i x = cf b ε P hor c R₀ N r (one u' hu') ρ τ a ω G v i x := by subst h; rfl

/-- normalized form of `comb_eq` -/
theorem comb_div (h : Relates 8 b ε P hor d J c R₀ N) {r : Readout J T} {C : ℝ} (hs : Side b ε hor d J r ρ τ C) (hC : C ≤ 6)
    {g u : L → ℝ} (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J) {bb : ℝ} (hb : 0 < bb) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) {ω : HB d J} (hω : ω ∈ Tz d J) (G : ML (pmC d J P hor)) (v) (i : Fin 4) (hi : v i = none) (x) :
    ∑ l, (g l : ℂ) * cf b ε P hor c R₀ N r (one (u l) (hu l)) ρ τ a ω G v i x =
      (bb : ℂ) * cf b ε P hor c R₀ N r (comb1 (fun l => g l / bb) u hu) ρ τ a ω G v i x := by
  rw [← comb_eq h hs hC _ u hu a hω G v i hi x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (bb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  push_cast; field_simp

theorem inj_mass {α K : Type} [Fintype α] [Fintype K] (A : Jet α) (v : K → Slot α) (hv : Injective v) : ∑ k, ‖A (v k)‖ ≤ A.mass := by
  unfold Jet.mass
  rw [← Finset.sum_image (f := fun u => ‖A u‖) (fun a _ b _ h => hv h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

/-- **one event, one density** -/
theorem ev_den (h : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F) (he : Ev b ε hor d J ρ τ)
    {g u : L → ℝ} (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J) {bb : ℝ} (hg : Part g u bb) {K : Type} [Fintype K] (e : K → E) (hinj : Injective e)
    {i i' : Fin 4} (hii : i' ≠ i) (x : Pl d) (a) {ω : HB d J} (hω : ω ∈ Tz d J) (G) :
    ∑ k, ‖∑ l, (g l : ℂ) * cf b ε P hor c R₀ N (none0 J) (one (u l) (hu l)) ρ τ a ω G (update vacant i' (some (.inr (e k)))) i x‖ ≤ bb * F a := by
  have hv (k) : (update (vacant : Slot (Coord Empty (Pl d) E)) i' (some (.inr (e k)))) i = none := by rw [update_of_ne hii.symm]; rfl
  rcases hg.nonneg.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    rw [Part.zero (h0 ▸ hg) _ fun l l' hl => cf_time _ _ _ hl _ _ _ _ _ _, norm_zero]
  simp only [comb_div h (none_side he) (by norm_num) hu h0 a hω G _ i (hv _) x, norm_mul, ← Finset.mul_sum]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  have p := ((none_side he).sum (comb1_side (hu := hu) he (hg.div h0))).probes (by norm_num)
  refine le_trans ?_ (h8.dom _ ρ τ p a ω hω G)
  refine inj_mass _ (fun k => update (ren (nm (Sum.inl : Empty → Empty ⊕ Unit) id) (update vacant i' (some (.inr (e k))))) i (some (.inl (.inr (), x)))) fun k k' hk => ?_
  have := congrFun hk i'
  simp [update_of_ne hii, ren, nm] at this
  exact hinj this

/-- the coefficient with two density slots -/
def two (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (c : Cst) (R₀ : ℝ) (N : ℕ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (i i' : Fin 4) (r r' : Readout J Unit) (a : (Interface.scalN b ε P hor d J c R₀ N).ι) (ω : HB d J) (G : ML (pmC d J P hor)) (x y : Pl d) : ℂ :=
  cf b ε P hor c R₀ N r r' ρ τ a ω G (update vacant i (some (.inl ((), x)))) i' y

theorem two_symm {i i' : Fin 4} (hii : i ≠ i') (r r' : Readout J Unit) (a) (ω : HB d J) (G) (x y : Pl d) :
    two b ε P hor c R₀ N ρ τ i i' r r' a ω G x y = two b ε P hor c R₀ N ρ τ i' i r' r a ω G y x := by
  have k := val_cf (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) (R := rsum r r') (r := r') (r1 := r)
    (fun _ => .inr ()) (.inl ()) (fun _ _ => rfl) (fun _ => rfl) a ω G (update vacant i' (some (.inl ((), y)))) i x
  refine Eq.trans ?_ k
  unfold two cf
  congr 1
  rw [ren_up, ren_up, update_comm hii]
  congr 2

/-- **two densities** -/
theorem den_den (h : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F) (he : Ev b ε hor d J ρ τ)
    {g u : L → ℝ} (hu : ∀ l, 0 ≤ u l ∧ u l ≤ J) {bb : ℝ} (hg : Part g u bb) {g' u' : L' → ℝ} (hu' : ∀ l, 0 ≤ u' l ∧ u' l ≤ J) {bb' : ℝ} (hg' : Part g' u' bb')
    {i i' : Fin 4} (hii : i ≠ i') (x y : Pl d) (a) {ω : HB d J} (hω : ω ∈ Tz d J) (G) :
    ‖∑ k, ∑ l, (g k : ℂ) * ((g' l : ℂ) * two b ε P hor c R₀ N ρ τ i i' (one (u k) (hu k)) (one (u' l) (hu' l)) a ω G x y)‖ ≤ bb * bb' * F a := by
  have hv : (update (vacant : Slot (Coord Unit (Pl d) E)) i (some (.inl ((), x)))) i' = none := by rw [update_of_ne hii.symm]; rfl
  have hv' : (update (vacant : Slot (Coord Unit (Pl d) E)) i' (some (.inl ((), y)))) i = none := by rw [update_of_ne hii]; rfl
  rcases hg'.nonneg.eq_or_lt with h0' | h0'
  · rw [← h0', mul_zero, zero_mul]
    refine (norm_eq_zero.2 (Finset.sum_eq_zero fun k _ => ?_)).le
    rw [← Finset.mul_sum, Part.zero (h0' ▸ hg') (fun l => two b ε P hor c R₀ N ρ τ i i' (one (u k) (hu k)) (one (u' l) (hu' l)) a ω G x y)
      fun l l' hl => cf_time _ _ _ hl _ _ _ _ _ _, mul_zero]
  let w' := comb1 (fun l => g' l / bb') u' hu'
  have s' : Side b ε hor d J w' ρ τ 1 := comb1_side he (hg'.div h0')
  have e1 (k) : ∑ l, (g k : ℂ) * ((g' l : ℂ) * two b ε P hor c R₀ N ρ τ i i' (one (u k) (hu k)) (one (u' l) (hu' l)) a ω G x y) =
      (bb' : ℂ) * ((g k : ℂ) * two b ε P hor c R₀ N ρ τ i' i w' (one (u k) (hu k)) a ω G y x) := by
    rw [← Finset.mul_sum, two_symm hii.symm]
    have := comb_div h (one_side he (u k) (hu k)) (by norm_num) hu' (g := g') h0' a hω G _ i' hv y
    unfold two
    rw [this]; ring
  simp only [e1]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0']
  rcases hg.nonneg.eq_or_lt with h0 | h0
  · rw [Part.zero (h0 ▸ hg) (fun k => two b ε P hor c R₀ N ρ τ i' i w' (one (u k) (hu k)) a ω G y x)
      fun l l' hl => cf_time _ _ _ hl _ _ _ _ _ _, ← h0]; simp
  have e2 := comb_div h s' (by norm_num) hu (g := g) h0 a hω G _ i hv' x
  unfold two
  rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have p := (s'.sum (comb1_side (hu := hu) he (hg.div h0))).probes (by norm_num)
  have q := h8.dom _ ρ τ p a ω hω G
  have q2 : ‖cf b ε P hor c R₀ N w' (comb1 (fun l => g l / bb) u hu) ρ τ a ω G (update vacant i' (some (.inl ((), y)))) i x‖ ≤ F a := by
    refine le_trans (le_of_eq ?_) ((inj_mass _ (fun _ : Unit => update (ren (nm Sum.inl id) (update vacant i' (some (.inl ((), y))))) i (some (.inl (.inr (), x)))) (fun _ _ _ => rfl)).trans q)
    simp [cf]
  calc _ ≤ bb' * (bb * F a) := by gcongr
    _ = _ := by ring
end FH.I1
#print axioms FH.I1.ev_den
#print axioms FH.I1.den_den
