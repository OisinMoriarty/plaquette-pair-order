/-
FH.C_Cite: applications inside Part C, proved on the abstract path model. 
(1) C.7 = (C14), (C15) from (C2), (C12), (C13): `C_7_holds`. (2) One raw singleton of C.5, Step 3: `raw_singleton`, from (C1).
(3) Integers of C.6 on the actual new family. (4) C.12(b), induction over all stages.
-/
import FH.C_Stmt
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.C
open FH FH.B Classical

theorem C_7_holds : C_7_stmt := by
  intro Cn Clow CU C' h1 h2 h3 h4
  refine ⟨2 * (C' + (Cn + Clow + CU)), ?_⟩
  intro M g R ys r₀ K Ccl ccl U hR hys g00 hc hl w0 hK hU hs hs1 hUb Q e r1 r2 ha hp G n x r m1 m2 m3 m4 D K₀
  have s1 : 1 ≤ M.side Q := hR.trans r1
  obtain ⟨hn, low⟩ := hl.C13 Q e r1 r2 ha hp
  set gp := gPow g (M.net Q e) with hgp
  have crude := hc.cube Q e G 0 (by simpa using hys) s1 hn
  simp only [w0, norm_one, one_mul] at crude
  have hKm : Measurable K₀ := (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (hK _)
  let h : M.Hist → ℝ≥0∞ := fun ω => er (Real.exp (U.on (M.cells Q) 0 ω G).re)
  have hh : Measurable h := (Real.measurable_exp.comp (Complex.measurable_re.comp (hU _ _))).ennreal_ofReal
  let fl : M.Hist → ℝ≥0∞ := fun ω => ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))
  have hfl : Measurable fl := Finset.measurable_prod _ fun i _ => hs _ _ _ _
  have fl1 : ∀ ω, fl ω ≤ 1 := fun ω => Finset.prod_le_one' fun i _ => by
    calc _ ≤ ∫⁻ _, 1 ∂M.trLaw (x i) (r i) (M.nT g (r i)) := lintegral_mono fun s => by
          unfold PM.fail; split <;> simp
      _ ≤ 1 := by rw [lintegral_one]; exact hs1 _ _ _
  have hE : Measurable fun ω => er (Real.exp (K₀ ω)) := (Real.measurable_exp.comp hKm).ennreal_ofReal
  -- the case `t = 1`, without flags
  have top : ∫⁻ ω, h ω * er (Real.exp (K₀ ω)) ∂M.ker g Q G e ≤ D * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3)) := by
    have a1 : gp * ∫⁻ ω, h ω * er (Real.exp (K₀ ω)) ∂M.ker g Q G e ≤ er (Real.exp ((Cn + CU) * M.side Q ^ 3)) := by
      calc _ ≤ gp * ∫⁻ ω, er (Real.exp (CU * M.side Q ^ 3)) * er (Real.exp (K₀ ω)) ∂M.ker g Q G e := by
            gcongr with ω
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hUb _ _ _)))
        _ = er (Real.exp (CU * M.side Q ^ 3)) * (gp * ∫⁻ ω, er (Real.exp (K₀ ω)) ∂M.ker g Q G e) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
        _ ≤ er (Real.exp (CU * M.side Q ^ 3)) * er (Real.exp (Cn * M.side Q ^ 3)) := mul_le_mul_left' crude _
        _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have a2 : er (Real.exp ((Cn + CU) * M.side Q ^ 3)) ≤ gp * (D * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3))) := by
      calc _ = er (Real.exp (-(Clow * M.side Q ^ 3))) * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        _ ≤ (gp * D) * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3)) := mul_le_mul_right' low _
        _ = _ := by ring
    by_cases gt : gp = ⊤
    · -- `g = 0` with `m ≠ 0` is excluded, so `gp < ∞`
      exfalso
      rw [hgp] at gt; unfold gPow at gt
      split at gt
      · simp at gt
      · next hm =>
        rcases ENNReal.pow_eq_top_iff.1 gt with ⟨h5, -⟩
        rw [ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero] at h5
        exact hm (hn (le_antisymm h5 g00))
    have g0 : gp ≠ 0 := by
      rw [hgp]; unfold gPow; split
      · simp
      · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    exact (ENNReal.mul_le_mul_left g0 gt).1 (a1.trans a2)
  constructor
  · intro t t0 t1
    let ν := (M.ker g Q G e).withDensity fun ω => h ω * fl ω
    have hm : Measurable fun ω => h ω * fl ω := hh.mul hfl
    have b0 : ν Set.univ ≤ D * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ))) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hl.C12 Q e r1 r2 ha hp G n x r m1 m2 m3 m4
    have b1 : ∫⁻ ω, er (Real.exp (K₀ ω)) ∂ν ≤ D * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hm hE]
      refine le_trans (lintegral_mono fun ω => ?_) top
      exact mul_le_mul_right' (mul_le_of_le_one_right' (fl1 ω)) _
    have := C_7 ν hKm b0 b1 t0 t1
    have hEt : Measurable fun ω => er (Real.exp (t * K₀ ω)) := (Real.measurable_exp.comp (hKm.const_mul t)).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hEt] at this
    exact this
  · let ν := (M.ker g Q G e).withDensity h
    have b1 : ∫⁻ ω, er (Real.exp (K₀ ω)) ∂ν ≤ D * er (Real.exp ((Cn + Clow + CU) * M.side Q ^ 3)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hh hE]; exact top
    have := C_15 (C' := C') (k := M.kE G) ν hKm (Nat.cast_nonneg _) (by positivity) b1
    have hS : MeasurableSet {ω | 2 * (C' + (Cn + Clow + CU)) * (M.side Q ^ 3 + M.kE G) < K₀ ω} := measurableSet_lt measurable_const hKm
    have hEt : Measurable fun ω => er (Real.exp (K₀ ω / 2)) := (Real.measurable_exp.comp (hKm.div_const 2)).ennreal_ofReal
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hh hEt hS] at this
    exact this

/-! ## One raw singleton (C.5, Step 3) -/

/-- **The two first summands cancel.** `q` fixed, trial `i` with cube `Q`. `Go` = all other markers, outside `Q`. `o` = the common factor
`O·w^{out}` as a function of the exterior record (the SAME `o` for both alternatives: `hX, hY`); `hX` also uses that inside `Q` the
functions read only the markers of `A`. Conclusion: true alternative = dummy alternative with `I_i N_i / D_i`. -/
theorem raw_singleton {M : PM} {g : ℝ} (hc : Cut M g) (U : Pot M) (L : Label M g) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n)
    (Go : ML M) (h1 : ∀ z ∈ Go, M.mcell z ∉ M.cells (q.2 i)) (h2 : ∀ θ, ∀ z ∈ L.marks θ, 0 < M.depth (q.2 i) (M.mcell z))
    (o : M.Ext → ℂ) (X : L.Θ → M.Hist → ℂ) (Y : M.Hist → ℂ)
    (hX : ∀ θ ω, X θ ω = o (M.ext (q.2 i) ω (L.marks θ.1 ∪ Go)) * (if M.adm g (q.2 i) (M.ext (q.2 i) ω (L.marks θ.1 ∪ Go)) then 1 else 0) *
      (M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) * L.f ω (L.marks θ.1) θ.1 θ.2 y *
        ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ)))
    (hY : ∀ ω, Y ω = o (M.ext (q.2 i) ω Go) * GAi U L y q i ω Go * (M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅)))
    (hD : ∀ e, M.adm g (q.2 i) e → (∃ ω, M.ext (q.2 i) ω Go = e) → Dint (g := g) U y (q.2 i) e ≠ 0)
    (iX : ∀ θ, Integrable (X θ) (M.mu g (L.marks θ.1 ∪ Go))) (iY : Integrable Y (M.mu g Go))
    (hF : ∀ ρ : Measure M.Ext, SFinite ρ → Integrable (fun p : L.Θ × M.Ext => ∫ ω, X p.1 ω ∂M.ker g (q.2 i) (L.marks p.1.1) p.2) (L.π.prod ρ))
    (sπ : SFinite L.π) :
    ∫ θ, ∫ ω, X θ ω ∂M.mu g (L.marks θ.1 ∪ Go) ∂L.π = ∫ ω, Y ω ∂M.mu g Go := by
  set Q := q.2 i with hQ
  obtain ⟨ρ, sρ, real, hρ⟩ := hc.C1 Q Go h1
  have eX : ∀ θ, ∫ ω, X θ ω ∂M.mu g (L.marks θ.1 ∪ Go) = ∫ e, ∫ ω, X θ ω ∂M.ker g Q (L.marks θ.1) e ∂ρ :=
    fun θ => (hρ _ (h2 θ.1) _ (iX θ)).2
  have eY := (hρ ∅ (by simp) Y (by simpa using iY)).2
  rw [Finset.empty_union] at eY
  rw [eY]
  simp_rw [eX]
  rw [integral_integral_swap (hF ρ sρ)]
  refine integral_congr_ae ?_
  filter_upwards [real] with e ⟨ω₀, he⟩
  let a : ℂ := if M.adm g Q e then 1 else 0
  have k1 : ∀ θ : L.Θ, ∫ ω, X θ ω ∂M.ker g Q (L.marks θ.1) e = o e * a *
      ∫ ω, M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω (L.marks θ.1)) * L.f ω (L.marks θ.1) θ.1 θ.2 y *
        ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ) ∂M.ker g Q (L.marks θ.1) e := by
    intro θ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hc.glue Q (L.marks θ.1) Go e (h2 θ.1)] with ω hω
    simp only [hX, hω ω₀ he, a]
  have k2 : ∫ ω, Y ω ∂M.ker g Q ∅ e = o e * (if M.adm g Q e then Nint U L y q i e / Dint (g := g) U y Q e else 0) * Dint (g := g) U y Q e := by
    unfold Dint
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hc.glue Q ∅ Go e (by simp)] with ω hω
    have := hω ω₀ he
    rw [Finset.empty_union] at this
    simp only [hY, GAi, this, ← hQ]; rfl
  simp_rw [k1]
  rw [integral_const_mul, k2]
  by_cases h : M.adm g Q e
  · simp only [a, if_pos h, mul_one]
    rw [mul_assoc, div_mul_cancel₀ _ (hD e h ⟨ω₀, he⟩)]; rfl
  · simp [a, h]

/-! ## Integers of C.6 on the actual family -/

theorem C_6_int {M : PM} {g : ℝ} (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ ε' : ℝ) (h : ∀ a, W ≤ (F.lab a).m) :
    ∀ a, 2 * W ≤ ((newFam U F R W j c₀ ε').lab a).m := by
  rintro (c | a | ⟨k, a⟩)
  · refine C_6_integers W _ c.2.1 fun i => ?_
    have : ∀ p : Particle F W, W ≤ (p.asLabel U F R W c₀).m := by rintro (b | b) <;> exact h _
    exact this _
  · exact not_lt.1 a.2
  · have := h a.1
    show 2 * W ≤ (ite _ _ _ : Label M g).m
    split
    · show 2 * W ≤ (F.lab a.1).m + W; omega
    · split
      · show 2 * W ≤ (F.lab a.1).m + W; omega
      · show 2 * W ≤ (F.lab a.1).m + W; omega

theorem stage_int {M : PM} {g : ℝ} (c : Cst) (R₀ : ℝ) (F₀ : Fam M g) (h : ∀ a, 1 ≤ (F₀.lab a).m) :
    ∀ j a, 2 ^ j ≤ ((stage c R₀ F₀ j).2.lab a).m
  | 0 => by simpa [stage] using h
  | j + 1 => by
      have := C_6_int (stage c R₀ F₀ j).1 (stage c R₀ F₀ j).2 (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j) (stage_int c R₀ F₀ h j)
      intro a; rw [pow_succ, mul_comm]; exact this a

/-! ## C.12(b): a constant drift cancels -/
section drift
variable {M : PM} {g : ℝ} (ℓ : M.Mk → ℂ) (b : Fld)
/-- `f` depends on `b` only through the lifts of its marks -/
def Drf (L : Label M g) : Prop := ∀ ω G θ s, L.f ω G θ s b = (∏ z ∈ L.marks θ, ℓ z) * L.f ω G θ s 0
/-- the potential does not see `b` -/
def Free (U : Pot M) : Prop := ∀ a ω G, U.val a ω G b = U.val a ω G 0
/-- **The identity `∑_{interior} d = function of e`** (l. 1303) in the form in which it is used: density times lifts of the inner marks is
a nonzero constant that depends on the exterior record only. For the actual model it is (B12), proved in FH.B_Work. -/
def Displ (g : ℝ) : Prop := ∀ Q e, ∃ φ : ℂ, φ ≠ 0 ∧ ∀ G, ∀ᵐ ω ∂M.ker g Q G e, M.wi Q b ω * ∏ z ∈ G, ℓ z = φ * M.wi Q 0 ω

theorem Free.on {U : Pot M} (h : Free b U) (X ω G) : U.on X b ω G = U.on X 0 ω G := by unfold Pot.on; simp only [h _ _ _]

theorem GAi_drift (hd : Displ ℓ b g) {U : Pot M} (hU : Free b U) {L : Label M g} (hL : Drf ℓ b L) {n : ℕ} (q : Tr M n) (i : Fin n) (ω G) :
    GAi U L b q i ω G = GAi U L 0 q i ω G := by
  unfold GAi
  set e := M.ext (q.2 i) ω G
  obtain ⟨φ, h0, h⟩ := hd (q.2 i) e
  have hD : Dint (g := g) U b (q.2 i) e = φ * Dint (g := g) U 0 (q.2 i) e := by
    unfold Dint; rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h ∅] with ω' h'
    rw [Finset.prod_empty, mul_one] at h'
    rw [h', hU.on, mul_assoc]
  have hN : Nint U L b q i e = φ * Nint U L 0 q i e := by
    unfold Nint; rw [← integral_const_mul]
    congr 1; funext θ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h (L.marks θ.1)] with ω' h'
    rw [hL, hU.on]
    linear_combination (Complex.exp (U.on (M.cells (q.2 i)) 0 ω' (L.marks θ.1)) * L.f ω' (L.marks θ.1) θ.1 θ.2 0 *
      ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω' (L.marks θ.1) : ℝ) : ℂ)) * h'
  simp only [hD, hN, mul_div_mul_left _ _ h0]

theorem GA_drift (hd : Displ ℓ b g) {U : Pot M} (hU : Free b U) {L : Label M g} (hL : Drf ℓ b L) (R ω G) :
    GA U L R b ω G = GA U L R 0 ω G := by
  unfold GA; simp only [GAi_drift ℓ b hd hU hL]

/-- state of the induction: potentials do not see `b`; a label is either of drift form with its marks in its footprint, or long (`m ≥ N`:
it contains a winding primitive, which keeps its actual lift) -/
def Inv (N : ℕ) (U : Pot M) (F : Fam M g) : Prop := Free b U ∧ ∀ a, N ≤ (F.lab a).m ∨ Drf ℓ b (F.lab a) ∧ ∀ θ, ∀ z ∈ (F.lab a).marks θ, M.mcell z ∈ (F.lab a).S

theorem Inv.step (hd : Displ ℓ b g) {N : ℕ} {U : Pot M} {F : Fam M g} (h : Inv ℓ b N U F) (R : ℝ) (W j : ℕ) (c₀ ε' : ℝ) (hW : 2 * W ≤ N)
    (hS : ∀ a, (F.lab a).S ⊆ tS R W (F.lab a)) : Inv ℓ b N (U.add (Vpot U F R W j)) (newFam U F R W j c₀ ε') := by
  obtain ⟨hU, hF⟩ := h
  have el : ∀ a, Elig W (F.lab a) → Drf ℓ b (F.lab a) ∧ ∀ θ, ∀ z ∈ (F.lab a).marks θ, M.mcell z ∈ (F.lab a).S := fun a ha =>
    (hF a).resolve_left fun h => by unfold Elig at ha; omega
  have hV : Free b (Vpot U F R W j) := fun a ω G => GA_drift ℓ b hd hU (el a.1 a.2).1 R ω G
  have hr : ∀ Q ω G, resF U F R W j Q b ω G = resF U F R W j Q 0 ω G := fun Q ω G => by unfold resF; rw [hV.on]
  refine ⟨?_, ?_⟩
  · rintro (a | a) ω G
    · exact hU a ω G
    · exact hV a ω G
  rintro (c | a | ⟨k, a⟩)
  · -- clusters
    let P : Fin c.1.1 → Label M g := fun i => (c.1.2 i).asLabel U F R W c₀
    by_cases hN : ∃ i, N ≤ (P i).m
    · obtain ⟨i, hi⟩ := hN
      exact .inl (hi.trans (Finset.single_le_sum (f := fun i => (P i).m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    push_neg at hN
    have hP : ∀ i, Drf ℓ b (P i) := by
      suffices key : ∀ p : Particle F W, (p.asLabel U F R W c₀).m < N → Drf ℓ b (p.asLabel U F R W c₀) from fun i => key _ (hN i)
      rintro (a | a) hi
      · exact ((hF a).resolve_left (not_le.2 hi)).1
      · intro ω G θ s
        show -GA U _ R b ω G = (∏ z ∈ (∅ : ML M), ℓ z) * -GA U _ R 0 ω G
        rw [Finset.prod_empty, one_mul, GA_drift ℓ b hd hU (el a.1 a.2).1]
    have hin : ∀ i θ, ∀ z ∈ (P i).marks θ, (c.1.2 i).tru = true ∧ M.mcell z ∈ (c.1.2 i).lab.S := by
      suffices key : ∀ p : Particle F W, (p.asLabel U F R W c₀).m < N → ∀ θ, ∀ z ∈ (p.asLabel U F R W c₀).marks θ,
        p.tru = true ∧ M.mcell z ∈ p.lab.S from fun i => key _ (hN i)
      rintro (a | a) hi θ z
      · exact fun hz => ⟨rfl, ((hF a).resolve_left (not_le.2 hi)).2 θ z hz⟩
      · exact fun hz => absurd hz (Finset.notMem_empty z)
    refine .inr ⟨fun ω G θ s => ?_, fun θ z hz => ?_⟩
    · have dis : ∀ i ∈ (Finset.univ : Finset (Fin c.1.1)), ∀ k ∈ (Finset.univ : Finset (Fin c.1.1)), i ≠ k →
          Disjoint ((P i).marks (θ i)) ((P k).marks (θ k)) := by
        intro i _ k _ hne
        rw [Finset.disjoint_left]
        intro z h1 h2
        have a1 := hin i _ z h1; have a2 := hin k _ z h2
        exact Finset.disjoint_left.1 (c.2.2.2 i k hne a1.1 a2.1) a1.2 a2.2
      show _ * ∏ i, (P i).f ω G (θ i) _ b = (∏ z ∈ Finset.univ.biUnion fun i => (P i).marks (θ i), ℓ z) * (_ * ∏ i, (P i).f ω G (θ i) _ 0)
      rw [Finset.prod_biUnion dis]
      simp only [hP _ ω G _ _]
      rw [Finset.prod_mul_distrib]; ring
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ?_⟩
      have key : ∀ p : Particle F W, p.lab.S ⊆ tS R W p.lab := by rintro (a | a) <;> exact hS _
      exact key _ (hin i _ z hi).2
  · exact hF a.1
  · have hE := el a.1 a.2
    have hS' : (F.lab a.1).S ⊆ M.B (F.lab a.1).anchor (32 * R) := by have := hS a.1; rwa [tS, if_pos a.2] at this
    right
    show Drf ℓ b (ite _ _ _ : Label M g) ∧ ∀ θ, ∀ z ∈ (ite _ _ _ : Label M g).marks θ, M.mcell z ∈ (ite _ _ _ : Label M g).S
    by_cases k0 : k = 0
    · rw [if_pos k0]
      refine ⟨fun ω G θ s => ?_, fun θ z hz => hS' (hE.2 θ.1 z hz)⟩
      show (F.lab a.1).f ω G θ.1 θ.2 b * _ = _ * ((F.lab a.1).f ω G θ.1 θ.2 0 * _)
      rw [hE.1, mul_assoc]; rfl
    rw [if_neg k0]
    by_cases k1 : k = 1
    · rw [if_pos k1]
      refine ⟨fun ω G θ s => ?_, fun θ z hz => hS' (hE.2 θ.1 z hz)⟩
      show (F.lab a.1).f ω G θ.1 s b * _ = _ * ((F.lab a.1).f ω G θ.1 s 0 * _)
      rw [hE.1, mul_assoc]
      simp only [hr]; rfl
    · rw [if_neg k1]
      refine ⟨fun ω G q s => ?_, fun θ z hz => absurd hz (Finset.notMem_empty z)⟩
      show excl _ R ω G _ = (∏ z ∈ (∅ : ML M), ℓ z) * excl _ R ω G _
      rw [Finset.prod_empty, one_mul]
      simp only [hr, GAi_drift ℓ b hd hU hE.1]

/-- **C.12(b)**: all potentials made before stage `J` are independent of `b` if `2^J ≤ N`, where every winding primitive has `m ≥ N`. The
text says "a primitive that winds never enters a ratio" and does not say which stages this allows; `N ≥ c·per` (last item of C.0, size bound). -/
theorem C_12_b (hd : Displ ℓ b g) (c : Cst) (R₀ : ℝ) (F₀ : Fam M g) (N : ℕ) (h₀ : Inv ℓ b N (Pot.zero M) F₀) :
    ∀ J, 2 ^ J ≤ N → (∀ j < J, ∀ a, ((stage c R₀ F₀ j).2.lab a).S ⊆ tS (c.Rj R₀ j) (2 ^ j) ((stage c R₀ F₀ j).2.lab a)) →
      Inv ℓ b N (stage c R₀ F₀ J).1 (stage c R₀ F₀ J).2
  | 0, _, _ => h₀
  | J + 1, hJ, hS => (C_12_b hd c R₀ F₀ N h₀ J ((Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)).trans hJ) fun j hj => hS j (by omega)).step
      ℓ b hd _ _ J _ _ (by rw [pow_succ] at hJ; omega) (hS J (by omega))
end drift

/-! ## The hypotheses on exponents and constants can be met -/
theorem params_ok : ∃ P : Params, ExpOk P ∧ ClearPar P (1 / 20) := by
  let P : Params := ⟨1, 0, 1, 0, 2 / 5, 1 / 1000, 9 / 10, 3 / 10, 1 / 2, 0, 1, 1, 256, 256, one_pos⟩
  have h : ExpOk P := by constructor <;> norm_num [P, Params.ξ₁]
  exact ⟨P, h, h, by norm_num, by norm_num, by norm_num [P], ⟨8, by norm_num [P]⟩, by simp [P, b₀], by simp [P], by norm_num [P], by norm_num [P]⟩
theorem cst_ok : ∃ c : Cst, c.Ok := by
  let c : Cst := ⟨2, 1 / 2, 26800, 1 / 32, 129, 200, 1, 256, 1, 1, 1, 1, 1 / 8, 1 / 8, 1, 1, 1⟩
  refine ⟨c, ⟨by norm_num [c], by norm_num [c], by norm_num [c], by norm_num [c], by norm_num [c], ⟨by norm_num [c], ?_, by norm_num [c]⟩,
    by norm_num [c], by norm_num [c], by norm_num [c]⟩⟩
  show (26800 : ℝ) ^ (1 / 32 : ℝ) < Real.sqrt 2
  rw [Real.sqrt_eq_rpow]
  calc (26800 : ℝ) ^ (1 / 32 : ℝ) < (2 ^ (16 : ℝ)) ^ (1 / 32 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul (by norm_num)]; norm_num

#print axioms params_ok
#print axioms cst_ok
#print axioms C_7_holds
#print axioms raw_singleton
#print axioms stage_int
#print axioms C_12_b
end FH.C
