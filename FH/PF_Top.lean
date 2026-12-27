/-
FH.PF_Top: **Theorem C.11(e)** in the abstract model: from the top comparison (C25) (`TopC`), one term of (C5) is at most `Z^Φ_per` times the product of the book values (`term_top`). No axioms, no `sorry`.
-/
import FH.PF_Abs
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
section one
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
/-- what (C22) uses of a label -/
structure TL (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (κ : ℝ) (y : Fld) (r₀ r₁ : ℝ) (L : Label M g) : Prop where
  lo : LO mG agree y L
  tp : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))
  p0 : IsProbabilityMeasure L.π₀
  bd : ∀ᵐ θ ∂L.π, ∀ ω G, ‖L.f ω G θ.1 θ.2 y‖ ≤ L.A * Real.exp (-(κ * M.kE (L.marks θ.1))) * L.ind ω G θ.2
  res : ∀ i, M.B (L.x i) (16 * L.r i) ⊆ L.S
  dis : ∀ i j, i ≠ j → Disjoint (M.B (L.x i) (16 * L.r i)) (M.B (L.x j) (16 * L.r j))
  rad : ∀ i, r₀ ≤ L.r i ∧ L.r i ≤ r₁
theorem TL.of5 {κ δ r₀ r₁ : ℝ} {L : Label M g} (hκ : 0 ≤ κ) (h : Ok5 mG agree κ δ L) (hr : ∀ i, r₀ ≤ L.r i ∧ L.r i ≤ r₁) {y : Fld} (hy : ‖y‖ ≤ δ) : TL mG agree κ y r₀ r₁ L := by
  haveI := h.prob
  haveI := fun i => (h.tri i).1
  refine ⟨LO.of5 hκ h hy, fun i => (h.tri i).1, h.prob, ?_, h.res, h.dis, hr⟩
  obtain ⟨gd, g1, g2, g3⟩ := h.gd
  have a1 : ∀ᵐ θ ∂L.π, gd θ.1 := by unfold Label.π; exact Measure.quasiMeasurePreserving_fst.ae g1
  have a2 : ∀ᵐ θ ∂L.π, ∀ i, TCl (L.x i) (L.r i) (θ.2 i) := by
    unfold Label.π
    exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) i).ae (h.tri i).2)
  filter_upwards [a1, a2] with θ h1 h2 ω G
  exact (g3 θ.1 h1 θ.2 h2).2.1 ω G y hy
/-- the flags of all labels as one label -/
def jl {n : ℕ} (L : Fin n → Label M g) : Label M g where
  S := ∅
  m := 1
  Θ₀ := Unit
  π₀ := Measure.dirac ()
  marks _ := ∅
  nF := Σ i, (L i).nF
  x a := (L a.1).x a.2
  r a := (L a.1).r a.2
  f _ _ _ _ _ := 0
  A := 0
def Zn (M : PM) (g : ℝ) (Φ : Pot M) (yc : Fld) : ℝ≥0∞ := ∫⁻ ω, er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω ∅).re) ∂M.mu g ∅
theorem topJ {Φ : Pot M} {y : Fin 4 → ℝ} {r₀ r₁ Ct ct : ℝ} (hT : TopC M g Φ y r₀ r₁ Ct ct) {n : ℕ} {L : Fin n → Label M g} {κ : ℝ} (hL : ∀ i, TL mG agree κ (fun i => (y i : ℂ)) r₀ r₁ (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S) (G : ML M) :
    ∫⁻ ω, er (‖M.w (fun i => (y i : ℂ)) ω‖ * Real.exp (Φ.tot (fun i => (y i : ℂ)) ω G).re) * ∏ a, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw ((jl L).x a) ((jl L).r a) (M.nT g ((jl L).r a)) ∂M.mu g G ≤
      Zn M g Φ (fun i => (y i : ℂ)) * er (Real.exp (Ct * M.kE G - ct * ∑ i, (L i).fsum)) := by
  let e := Fintype.equivFin (jl L).nF
  have dj : ∀ a b : (jl L).nF, a ≠ b → Disjoint (M.B ((jl L).x a) (16 * (jl L).r a)) (M.B ((jl L).x b) (16 * (jl L).r b)) := by
    rintro ⟨i, a⟩ ⟨k, b⟩ h
    by_cases hik : i = k
    · subst hik; exact (hL i).dis a b fun q => h (by rw [q])
    · exact (hd i k hik).mono ((hL i).res a) ((hL k).res b)
  have h := hT G (Fintype.card (jl L).nF) (fun k => (jl L).x (e.symm k)) (fun k => (jl L).r (e.symm k)) (fun k => (hL _).rad _) fun i k hik => dj _ _ fun q => hik (e.symm.injective q)
  dsimp only at h
  have s : ∑ k, (jl L).r (e.symm k) ^ (3 / 2 : ℝ) = ∑ i, (L i).fsum := by
    rw [e.symm.sum_comp fun a => (jl L).r a ^ (3 / 2 : ℝ)]
    exact Fintype.sum_sigma _
  rw [s] at h
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  congr 1
  exact (e.symm.prod_comp fun a => ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw ((jl L).x a) ((jl L).r a) (M.nT g ((jl L).r a))).symm
theorem fail_nn {n : ℕ} (q : Tr M n) (ω G) : 0 ≤ M.fail g q ω G := by rcases FH.R6.fail01 (g := g) q ω G with h | h <;> rw [h]; exact zero_le_one
theorem ind_nn (L : Label M g) (ω G s) : 0 ≤ L.ind ω G s := Finset.prod_nonneg fun i _ => fail_nn _ _ _
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)
/-- the flattened indicators -/
theorem ind_fl {n : ℕ} (L : Fin n → Label M g) (ω : M.Hist) (G : ML M) (s : ∀ i, (L i).Smp) :
    ∏ i, er ((L i).ind ω G (s i)) = er ((jl L).ind ω G (sgPi (fun a : Σ i, (L i).nF => Tr M (M.nT g ((L a.1).r a.2))) s)) := by
  refine (ENNReal.ofReal_prod_of_nonneg fun i _ => ind_nn _ _ _ _).symm.trans (congrArg ENNReal.ofReal ?_)
  unfold Label.ind
  exact (Fintype.prod_sigma (fun a : Σ i, (L i).nF => M.fail g (s a.1 a.2) ω G)).symm
include hM in
theorem ind_jm (L : Label M g) (G : ML M) : Measurable fun p : L.Smp × M.Hist => er (L.ind p.2 G p.1) := by
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => ?_)
  have mm : Measurable fun p : L.Smp × M.Hist => (p.1 a, p.2, G) := ((measurable_pi_apply a).comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  exact (failm hM _).comp mm
theorem sw_ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (π : Measure α) (μ : Measure β) [SFinite π] [SFinite μ] {D : β → ℝ≥0∞} (mD : Measurable D) {I : β → α → ℝ≥0∞} (mI : Measurable fun p : α × β => I p.2 p.1) :
    ∫⁻ s, ∫⁻ ω, D ω * I ω s ∂μ ∂π = ∫⁻ ω, D ω * ∫⁻ s, I ω s ∂π ∂μ := by
  rw [lintegral_lintegral_swap (f := fun s ω => D ω * I ω s) ((mD.comp measurable_snd).mul mI).aemeasurable]
  exact lintegral_congr fun ω => lintegral_const_mul _ (mI.comp (measurable_id.prodMk measurable_const))
include hM in
theorem swap1 (L : Label M g) (h : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))) (G : ML M) (μ : Measure M.Hist) [IsFiniteMeasure μ] {D : M.Hist → ℝ≥0∞} (mD : Measurable D) :
    ∫⁻ s : L.Smp, ∫⁻ ω, D ω * er (L.ind ω G s) ∂μ ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) = ∫⁻ ω, D ω * ∏ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)) ∂μ := by
  haveI := h
  haveI : IsProbabilityMeasure (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) := inferInstance
  rw [sw_ (Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) μ mD (ind_jm hM L G)]
  refine lintegral_congr fun ω => ?_
  rw [ind_int hM L h ω G]
include hM in
/-- for fixed marks: the samples of the flags are integrated -/
theorem smp_eq {n : ℕ} (L : Fin n → Label M g) (hp : ∀ i k, IsProbabilityMeasure (M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k)))) (G : ML M) (μ : Measure M.Hist) [IsFiniteMeasure μ] {D : M.Hist → ℝ≥0∞} (mD : Measurable D) :
    ∫⁻ s : ∀ i, (L i).Smp, ∫⁻ ω, D ω * ∏ i, er ((L i).ind ω G (s i)) ∂μ ∂Measure.pi (fun i => Measure.pi fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))) =
      ∫⁻ ω, D ω * ∏ a, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw ((jl L).x a) ((jl L).r a) (M.nT g ((jl L).r a)) ∂μ := by
  let ν : ∀ a : Σ i, (L i).nF, Measure (Tr M (M.nT g ((L a.1).r a.2))) := fun s => M.trLaw ((L s.1).x s.2) ((L s.1).r s.2) _
  haveI hν : ∀ s, IsProbabilityMeasure (ν s) := fun s => hp s.1 s.2
  have mp := sgPi_mp (J := fun i => (L i).nF) ν
  rw [← swap1 hM (jl L) (fun a => hp a.1 a.2) G μ mD]
  refine (lintegral_congr fun s => lintegral_congr fun ω => ?_).trans (mp.lintegral_comp_emb (sgPi _).measurableEmbedding (fun s : (jl L).Smp => ∫⁻ ω, D ω * er ((jl L).ind ω G s) ∂μ))
  rw [ind_fl]
include hM in
theorem smp_le {Φ : Pot M} {y : Fin 4 → ℝ} {r₀ r₁ Ct ct : ℝ} (hT : TopC M g Φ y r₀ r₁ Ct ct) (mE : ∀ G, Measurable fun ω => er (‖M.w (fun i => (y i : ℂ)) ω‖ * Real.exp (Φ.tot (fun i => (y i : ℂ)) ω G).re)) (fin : ∀ G, IsFiniteMeasure (M.mu g G))
    {n : ℕ} {L : Fin n → Label M g} {κ : ℝ} (hL : ∀ i, TL mG agree κ (fun i => (y i : ℂ)) r₀ r₁ (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S) (G : ML M) :
    ∫⁻ s : ∀ i, (L i).Smp, ∫⁻ ω, er (‖M.w (fun i => (y i : ℂ)) ω‖ * Real.exp (Φ.tot (fun i => (y i : ℂ)) ω G).re) * ∏ i, er ((L i).ind ω G (s i)) ∂M.mu g G ∂Measure.pi (fun i => Measure.pi fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))) ≤
      Zn M g Φ (fun i => (y i : ℂ)) * er (Real.exp (Ct * M.kE G - ct * ∑ i, (L i).fsum)) := by
  haveI := fin G
  exact (smp_eq hM L (fun i => (hL i).tp) G (M.mu g G) (mE G)).trans_le (topJ hT hL hd G)
theorem fs0 {κ r₀ r₁ : ℝ} {y : Fld} (hr : 0 ≤ r₀) {L : Label M g} (h : TL mG agree κ y r₀ r₁ L) : 0 ≤ L.fsum := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hr.trans (h.rad i).1) _
/-- `|w e^Φ ∏ f|` -/
lemma en_mul {n : ℕ} (w z : ℂ) (f : Fin n → ℂ) : ‖w * Complex.exp z * ∏ i, f i‖ₑ = er (‖w‖ * Real.exp z.re) * ∏ i, er ‖f i‖ := by
  rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_exp, norm_prod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _]
/-- the bookkeeping of one list -/
lemma bk_le {n : ℕ} {κ Ct ct c₀ : ℝ} (h1 : Ct ≤ κ) (h2 : c₀ ≤ ct) (A k f : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i) (hk : ∀ i, 0 ≤ k i) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, er (A i * Real.exp (-(κ * k i)))) * er (Real.exp (Ct * ∑ i, k i - ct * ∑ i, f i)) ≤ ∏ i, er (A i * Real.exp (-(c₀ * f i))) := by
  have e : Real.exp (Ct * ∑ i, k i - ct * ∑ i, f i) = ∏ i, Real.exp (Ct * k i - ct * f i) := by rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e, show er (∏ i, Real.exp (Ct * k i - ct * f i)) = ∏ i, er (Real.exp (Ct * k i - ct * f i)) from ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (hA i) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hA i)
  nlinarith [mul_le_mul_of_nonneg_right h1 (hk i), mul_le_mul_of_nonneg_right h2 (hf i)]
include hM in
/-- **one term** is at most `Z^Φ_per ∏ b_{A_i}` -/
theorem term_top {Φ : Pot M} {y : Fin 4 → ℝ} {r₀ r₁ Ct ct : ℝ} (hT : TopC M g Φ y r₀ r₁ Ct ct) (mE : ∀ G, Measurable fun ω => er (‖M.w (fun i => (y i : ℂ)) ω‖ * Real.exp (Φ.tot (fun i => (y i : ℂ)) ω G).re)) (fin : ∀ G, IsFiniteMeasure (M.mu g G))
    {n : ℕ} {L : Fin n → Label M g} {κ c₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ) (h2 : c₀ ≤ ct) (hL : ∀ i, TL mG agree κ (fun i => (y i : ℂ)) r₀ r₁ (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S) :
    ‖Te L (fun ω G => M.w (fun i => (y i : ℂ)) ω * Complex.exp (Φ.tot (fun i => (y i : ℂ)) ω G)) (fun i => (y i : ℂ))‖ₑ ≤ Zn M g Φ (fun i => (y i : ℂ)) * ∏ i, er ((L i).book c₀) := by
  haveI := fun i => (hL i).p0
  haveI := fun i => (hL i).lo.prob
  haveI : ∀ i k, IsProbabilityMeasure (M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))) := fun i => (hL i).tp
  let yc : Fld := fun i => (y i : ℂ)
  let E : M.Hist → ML M → ℝ≥0∞ := fun ω G => er (‖M.w yc ω‖ * Real.exp (Φ.tot yc ω G).re)
  let Cc : (∀ i, (L i).Θ₀) → ℝ≥0∞ := fun a => ∏ i, er ((L i).A * Real.exp (-(κ * M.kE ((L i).marks (a i)))))
  let GG : (∀ i, (L i).Θ₀) → ML M := fun a => Finset.univ.biUnion fun i => (L i).marks (a i)
  have b1 : ∀ᵐ θ ∂piM L, ‖inn L (fun ω G => M.w yc ω * Complex.exp (Φ.tot yc ω G)) yc θ‖ₑ ≤ Cc (fun i => (θ i).1) * ∫⁻ ω, E ω (GG fun i => (θ i).1) * ∏ i, er ((L i).ind ω (GG fun i => (θ i).1) (θ i).2) ∂M.mu g (GG fun i => (θ i).1) := by
    filter_upwards [ae_L (fun i => (hL i).lo) fun i => (hL i).bd] with θ h
    have ct : Cc (fun i => (θ i).1) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ ct]
    unfold inn
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
    dsimp only
    rw [en_mul]
    have : ∏ i, er ‖(L i).f ω (unM L θ) (θ i).1 (θ i).2 yc‖ ≤ Cc (fun i => (θ i).1) * ∏ i, er ((L i).ind ω (unM L θ) (θ i).2) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod' fun i _ => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (hL i).lo.A0 (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (h i ω _)
    refine (mul_le_mul_left' this _).trans (le_of_eq ?_)
    exact mul_left_comm _ _ _
  unfold Te
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae b1).trans ?_)
  have mp := prPi_mp (fun i => (L i).π₀) fun i => Measure.pi fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))
  refine (le_of_eq (mp.lintegral_comp_emb (prPi _ _).measurableEmbedding (fun θ : ∀ i, (L i).Θ => Cc (fun i => (θ i).1) * ∫⁻ ω, E ω (GG fun i => (θ i).1) * ∏ i, er ((L i).ind ω (GG fun i => (θ i).1) (θ i).2) ∂M.mu g (GG fun i => (θ i).1))).symm).trans ?_
  refine (lintegral_prod_le _).trans ?_
  refine (lintegral_mono (g := fun _ => Zn M g Φ yc * ∏ i, er ((L i).book c₀)) fun a => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have ct' : Cc a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  refine (le_of_eq (lintegral_const_mul' (Cc a) _ ct')).trans ((mul_le_mul_left' (smp_le hM hT mE fin hL hd (GG a)) _).trans ?_)
  rw [mul_left_comm]
  refine mul_le_mul_left' ?_ _
  have ke : (M.kE (GG a) : ℝ) = ∑ i, (M.kE ((L i).marks (a i)) : ℝ) := by
    have := FH.R6.kE_union hM.balg (fun i => (L i).marks (a i)) fun i k h => Finset.disjoint_left.2 fun z hz hz' => Finset.disjoint_left.1 (hd i k h) ((hL i).lo.inside _ z hz) ((hL k).lo.inside _ z hz')
    exact_mod_cast this
  rw [ke]
  exact bk_le h1 h2 (fun i => (L i).A) (fun i => (M.kE ((L i).marks (a i)) : ℝ)) (fun i => (L i).fsum) (fun i => (hL i).lo.A0) (fun i => Nat.cast_nonneg _) fun i => fs0 h0 (hL i)
end one
end FH.PF
#print axioms FH.PF.term_top
#print axioms FH.PF.smp_le
