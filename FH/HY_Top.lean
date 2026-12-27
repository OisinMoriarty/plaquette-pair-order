/-
FH.HY_Top: the sum over the lists of (C5) with a majorant (the step "Sum over lists" of Theorems H.1 and C.12(c)), for ANY density `E` and any complex field, and with the comparison (C25) asked ONLY for the mark lists
that occur (`ok`), not for every finite set of markers as in `FH.C.TopC`, and only for flags whose trial laws are probability measures. `term_gen`, `top_gen`. The proofs are those of FH.PF_Top, FH.PF_Top2. No axioms, no `sorry`.
-/
import FH.PF_Top2
import FH.CN_Sep
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.C FH.R5 FH.R6 FH.PF FH.PB Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
/-- comparison with the constant `Zb`: all lists of flags with disjoint reserved balls, mark lists satisfying `ok` and the separation condition of (C25), l. 1272 as corrected. Every mark in a reserved ball lies in its inner ball. This is the version used for the uncapped trial law -/
def Maj (M : PM) (ok : Finset M.Cell → ML M → Prop) (g : ℝ) (E : M.Hist → ML M → ℂ) (Zb : ℝ≥0∞) (r₀ r₁ Ct ct : ℝ) : Prop :=
  ∀ G : ML M, (∃ X, ok X G) → ∀ (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), (∀ i, r₀ ≤ r i ∧ r i ≤ r₁) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) → (∀ i, IsProbabilityMeasure (M.trLaw (x i) (r i) (M.nT g (r i)))) →
    FH.R6.CN.MSep M G x r → ∫⁻ ω, ‖E ω G‖ₑ * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.mu g G ≤ Zb * er (Real.exp (Ct * M.kE G - ct * ∑ i, r i ^ (3 / 2 : ℝ)))
theorem Maj.nil {E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {r₀ r₁ Ct ct : ℝ} (hk : OkC ok) (b0 : M.kE ∅ = 0) (h : Maj M ok g E Zb r₀ r₁ Ct ct) : ∫⁻ ω, ‖E ω ∅‖ₑ ∂M.mu g ∅ ≤ Zb := by
  have := h ∅ ⟨_, hk.empty⟩ 0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  simpa [b0] using this
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)
theorem maj_J {E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {r₀ r₁ Ct ct : ℝ} (hT : Maj M ok g E Zb r₀ r₁ Ct ct) {y : Fld} {n : ℕ} {L : Fin n → Label M g} {κ : ℝ} (hL : ∀ i, TL mG agree κ y r₀ r₁ (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S) (G : ML M) (hG : (∃ X, ok X G) ∧ FH.R6.CN.MSep M G (jl L).x (jl L).r) :
    ∫⁻ ω, ‖E ω G‖ₑ * ∏ a, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw ((jl L).x a) ((jl L).r a) (M.nT g ((jl L).r a)) ∂M.mu g G ≤ Zb * er (Real.exp (Ct * M.kE G - ct * ∑ i, (L i).fsum)) := by
  let e := Fintype.equivFin (jl L).nF
  have dj : ∀ a b : (jl L).nF, a ≠ b → Disjoint (M.B ((jl L).x a) (16 * (jl L).r a)) (M.B ((jl L).x b) (16 * (jl L).r b)) := by
    rintro ⟨i, a⟩ ⟨k, b⟩ h
    by_cases hik : i = k
    · subst hik; exact (hL i).dis a b fun q => h (by rw [q])
    · exact (hd i k hik).mono ((hL i).res a) ((hL k).res b)
  have h := hT G hG.1 (Fintype.card (jl L).nF) (fun k => (jl L).x (e.symm k)) (fun k => (jl L).r (e.symm k)) (fun k => (hL _).rad _) (fun i k hik => dj _ _ (fun q => hik (e.symm.injective q))) (fun k => (hL _).tp _) (fun k => hG.2 (e.symm k))
  dsimp only at h
  have s : ∑ k, (jl L).r (e.symm k) ^ (3 / 2 : ℝ) = ∑ i, (L i).fsum := by
    rw [e.symm.sum_comp fun a => (jl L).r a ^ (3 / 2 : ℝ)]
    exact Fintype.sum_sigma _
  rw [s] at h
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
  congr 1
  exact (e.symm.prod_comp fun a => ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw ((jl L).x a) ((jl L).r a) (M.nT g ((jl L).r a))).symm
include hM in
/-- **one term** -/
theorem term_gen (hk : OkC ok) {E : M.Hist → ML M → ℂ} {Zb : ℝ≥0∞} {y : Fld} {r₀ r₁ Ct ct : ℝ} (hT : Maj M ok g E Zb r₀ r₁ Ct ct) (mE : ∀ G, Measurable fun ω => ‖E ω G‖ₑ) (fin : ∀ G, IsFiniteMeasure (M.mu g G))
    {n : ℕ} {L : Fin n → Label M g} {κ c₀ : ℝ} (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ) (h2 : c₀ ≤ ct) (hL : ∀ i, TL mG agree κ y r₀ r₁ (L i)) (hko : ∀ i, FH.R6.CN.LokS ok (L i)) (hd : ∀ i j, i ≠ j → Disjoint (L i).S (L j).S) :
    ‖Te L E y‖ₑ ≤ Zb * ∏ i, er ((L i).book c₀) := by
  haveI := fun i => (hL i).p0
  haveI := fun i => (hL i).lo.prob
  haveI : ∀ i k, IsProbabilityMeasure (M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))) := fun i => (hL i).tp
  let Cc : (∀ i, (L i).Θ₀) → ℝ≥0∞ := fun a => ∏ i, er ((L i).A * Real.exp (-(κ * M.kE ((L i).marks (a i)))))
  let GG : (∀ i, (L i).Θ₀) → ML M := fun a => Finset.univ.biUnion fun i => (L i).marks (a i)
  -- the union of the marks has the property wherever the product of the coefficients is not zero
  have oku : ∀ (θ : ∀ i, (L i).Θ) (ω : M.Hist), ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y ≠ 0 → (∃ X, ok X (unM L θ)) ∧ FH.R6.CN.MSep M (unM L θ) (jl L).x (jl L).r := fun θ ω h => by
    have hi := fun i => (hko i).1 ω _ (θ i).1 (θ i).2 y (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i))
    have key : ∀ I : Finset (Fin n), ok (I.biUnion fun i => (L i).S) (I.biUnion fun i => (L i).marks (θ i).1) := fun I => by
      induction I using Finset.induction_on with
      | empty => simpa using hk.empty
      | insert i I hi' ih =>
        rw [Finset.biUnion_insert, Finset.biUnion_insert]
        refine hk.union _ _ _ _ ?_ (hi i) ih
        exact (Finset.disjoint_biUnion_right _ _ _).2 fun k hk' => hd i k fun e => hi' (e ▸ hk')
    refine ⟨⟨_, key Finset.univ⟩, ?_⟩
    rintro ⟨i, a⟩ z hz hm
    obtain ⟨k, _, hkz⟩ := Finset.mem_biUnion.mp hz
    by_cases he : i = k
    · subst k
      exact (hko i).2 ω (unM L θ) (θ i).1 (θ i).2 y
        (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)) a z hkz hm
    · exact (Finset.disjoint_left.mp (hd i k he) ((hL i).res a hm)
        ((hL k).lo.inside (θ k).1 z hkz)).elim
  let In : (∀ i, (L i).Θ) → ℝ≥0∞ := fun θ => if (∃ X, ok X (GG fun i => (θ i).1)) ∧ FH.R6.CN.MSep M (GG fun i => (θ i).1) (jl L).x (jl L).r then Cc (fun i => (θ i).1) * ∫⁻ ω, ‖E ω (GG fun i => (θ i).1)‖ₑ * ∏ i, er ((L i).ind ω (GG fun i => (θ i).1) (θ i).2) ∂M.mu g (GG fun i => (θ i).1) else 0
  have b1 : ∀ᵐ θ ∂piM L, ‖inn L E y θ‖ₑ ≤ In θ := by
    filter_upwards [ae_L (fun i => (hL i).lo) fun i => (hL i).bd] with θ h
    by_cases o : (∃ X, ok X (GG fun i => (θ i).1)) ∧ FH.R6.CN.MSep M (GG fun i => (θ i).1) (jl L).x (jl L).r
    · simp only [In, if_pos o]
      have ct : Cc (fun i => (θ i).1) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
      rw [← lintegral_const_mul' _ _ ct]
      unfold inn
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ω => ?_)
      dsimp only
      rw [enorm_mul]
      have p : ‖∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y‖ₑ = ∏ i, er ‖(L i).f ω (unM L θ) (θ i).1 (θ i).2 y‖ := by
        rw [← ofReal_norm, norm_prod]; exact ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg _
      rw [p]
      have : ∏ i, er ‖(L i).f ω (unM L θ) (θ i).1 (θ i).2 y‖ ≤ Cc (fun i => (θ i).1) * ∏ i, er ((L i).ind ω (unM L θ) (θ i).2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (hL i).lo.A0 (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (h i ω _)
      refine (mul_le_mul_left' this _).trans (le_of_eq ?_)
      exact mul_left_comm _ _ _
    · have z : ∀ ω, ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y = 0 := fun ω => by_contra fun h => o (oku θ ω h)
      have : inn L E y θ = 0 := by unfold inn; simp only [z, mul_zero, integral_zero]
      rw [this]; simp
  unfold Te
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae b1).trans ?_)
  have mp := prPi_mp (fun i => (L i).π₀) fun i => Measure.pi fun k => M.trLaw ((L i).x k) ((L i).r k) (M.nT g ((L i).r k))
  refine (le_of_eq (mp.lintegral_comp_emb (prPi _ _).measurableEmbedding In).symm).trans ?_
  refine (lintegral_prod_le _).trans ?_
  refine (lintegral_mono (g := fun _ => Zb * ∏ i, er ((L i).book c₀)) fun a => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  by_cases o : (∃ X, ok X (GG a)) ∧ FH.R6.CN.MSep M (GG a) (jl L).x (jl L).r
  · have ct' : Cc a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
    have e : ∀ s : ∀ i, (L i).Smp, In (prPi _ _ (a, s)) = Cc a * ∫⁻ ω, ‖E ω (GG a)‖ₑ * ∏ i, er ((L i).ind ω (GG a) (s i)) ∂M.mu g (GG a) := fun s => if_pos o
    refine (le_of_eq (lintegral_congr e)).trans ?_
    haveI := fin (GG a)
    refine (le_of_eq (lintegral_const_mul' (Cc a) _ ct')).trans ((mul_le_mul_left' ((smp_eq hM L (fun i => (hL i).tp) (GG a) (M.mu g (GG a)) (mE (GG a))).trans_le (maj_J hT hL hd (GG a) o)) _).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_left' ?_ _
    have ke : (M.kE (GG a) : ℝ) = ∑ i, (M.kE ((L i).marks (a i)) : ℝ) := by
      have := FH.R6.kE_union hM.balg (fun i => (L i).marks (a i)) fun i k h => Finset.disjoint_left.2 fun z hz hz' => Finset.disjoint_left.1 (hd i k h) ((hL i).lo.inside _ z hz) ((hL k).lo.inside _ z hz')
      exact_mod_cast this
    rw [ke]
    exact bk_le h1 h2 (fun i => (L i).A) (fun i => (M.kE ((L i).marks (a i)) : ℝ)) (fun i => (L i).fsum) (fun i => (hL i).lo.A0) (fun i => Nat.cast_nonneg _) fun i => fs0 h0 (hL i)
  · have e : ∀ s : ∀ i, (L i).Smp, In (prPi _ _ (a, s)) = 0 := fun s => if_neg o
    refine (le_of_eq (lintegral_congr e)).trans ?_
    simp
include hM in
/-- **the sum over all lists**: the empty list counts `Zb`, all others together `Zb (e^b - 1)` -/
theorem top_gen (hk : OkC ok) (ev : Ev M mG g) {Φ : Pot M} {F : Fam M g} {y : Fld} {r₀ r₁ Ct ct κ c₀ b : ℝ} {K : ℝ≥0} {Zb : ℝ≥0∞}
    (hT : Maj M ok g (fun ω G => M.w y ω * Complex.exp (Φ.tot y ω G)) Zb r₀ r₁ Ct ct)
    (hE : EO mG g (fun ω G => M.w y ω * Complex.exp (Φ.tot y ω G)) K) (hS : LS mG agree y F.lab) (h0 : 0 ≤ r₀) (h1 : Ct ≤ κ) (h2 : c₀ ≤ ct)
    (hL : ∀ a, TL mG agree κ y r₀ r₁ (F.lab a)) (hko : ∀ a, FH.R6.CN.LokS ok (F.lab a)) (hb : 0 ≤ b) (hs : ∑' a, er ((F.lab a).book c₀) ≤ er b) :
    Zb + ‖Zrep Φ F y - FH.C.Zper M g Φ y‖ₑ ≤ Zb * er (Real.exp b) := by
  let E : M.Hist → ML M → ℂ := fun ω G => M.w y ω * Complex.exp (Φ.tot y ω G)
  have mE : ∀ G, Measurable fun ω => ‖E ω G‖ₑ := fun G => (hE.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have s := Zs_sum (T := fun a => (F.lab a).S) ev hE hS
  let t : Ls F.ι → ℂ := fun x => ((wf x.1 : ℝ) : ℂ) * zt F.lab (fun a => (F.lab a).S) E y x.2
  let x0 : Ls F.ι := ⟨0, fun i => i.elim0⟩
  have t0 : t x0 = FH.C.Zper M g Φ y := by
    have hp : Pairwise fun i j : Fin 0 => Disjoint (F.lab (x0.2 i)).S (F.lab (x0.2 j)).S := fun i => i.elim0
    show ((wf 0 : ℝ) : ℂ) * (if Pairwise fun i j : Fin 0 => Disjoint (F.lab (x0.2 i)).S (F.lab (x0.2 j)).S then Te (fun i => F.lab (x0.2 i)) E y else 0) = _
    rw [if_pos hp, Te_nil]; unfold wf FH.C.Zper; simp [E]
  have z : Zrep Φ F y = ∑' x, t x := Zrep_eq ev hE hS
  have tb : ∀ x, ‖t x‖ₑ ≤ Zb * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀)) := fun x => by
    rw [nw, mul_left_comm]
    refine mul_le_mul_left' ?_ _
    unfold zt; split_ifs with h
    · exact term_gen hM hk hT mE ev.fin h0 h1 h2 (fun i => hL (x.2 i)) (fun i => hko _) fun i k hik => h hik
    · simp
  have un : ∀ x : Ls F.ι, x.1 = 0 → x = x0 := by
    rintro ⟨n, p⟩ h; obtain rfl : n = 0 := h; congr 1; exact funext fun i => i.elim0
  have sp : ∑' x, t x = t x0 + ∑' x, (if x = x0 then 0 else t x) := s.tsum_eq_add_tsum_ite x0
  have total : ∑' x : Ls F.ι, Zb * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀)) ≤ Zb * er (Real.exp b) := by
    rw [ENNReal.tsum_mul_left]; exact mul_le_mul_left' (expS (fun a => er ((F.lab a).book c₀)) hb hs) _
  have sp2 := ENNReal.tsum_eq_add_tsum_ite (f := fun x : Ls F.ι => Zb * ((wf x.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x.2 i)).book c₀))) x0
  have v0 : Zb * ((wf x0.1 : ℝ≥0∞) * ∏ i, er ((F.lab (x0.2 i)).book c₀)) = Zb := by
    show Zb * ((wf 0 : ℝ≥0∞) * ∏ i : Fin 0, _) = Zb
    unfold wf; simp
  have e1 : Zrep Φ F y - FH.C.Zper M g Φ y = ∑' x, (if x = x0 then 0 else t x) := by rw [z, sp, t0, add_sub_cancel_left]
  rw [e1]
  refine le_trans ?_ total
  rw [sp2, v0]
  refine add_le_add_left ((enorm_tsum_le_tsum_enorm).trans (ENNReal.tsum_le_tsum fun x => ?_)) _
  split_ifs
  · simp
  · exact tb x
end FH.HY
#print axioms FH.HY.term_gen
#print axioms FH.HY.top_gen
