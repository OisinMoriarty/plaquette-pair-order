/-
FH.W13L_Family. The five kinds of C.5 in the jet norm: support of the marks, and size at the cost `B86A.need`.
(Copy of FH.W13_Family for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Site
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ trialJ chooseJ particleJ clusterJ
  failedJ trueResJ dumResJ newFamJ earlier excludeJ)
open FH.B86A (liftA lifted fee cost need)

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {L L' : Label M 0}
  {W : InnerJ α M} {P : PotJ α U} {f : FamJ α F} {H : LabelJ α L} {H' : LabelJ α L'}

theorem Legal.choose {p : Prop} [d : Decidable p] (h : p → Legal ok H) (h' : ¬p → Legal ok H') :
    Legal ok (chooseJ p H H') := by
  cases d with
  | isTrue hp => exact h hp
  | isFalse hp => exact h' hp

theorem Bound.choose {p : Prop} [d : Decidable p] {κ A : ℝ} (h : p → Bound κ A H) (h' : ¬p → Bound κ A H') :
    Bound κ A (chooseJ p H H') := by
  cases d with
  | isTrue hp => exact h hp
  | isFalse hp => exact h' hp

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
local notation "R" => c.Rj R₀ j

include hM hc th st hok in
/-- the marks of every new label are legal wherever its jet is not zero -/
theorem fam_legal (hf : ∀ a, Legal ok (f.lab a)) (b e : ℝ) :
    ∀ a, Legal ok ((newFamJ W P f R (2^j) j b e).lab a) := by
  rintro (cl | a | ⟨k,a⟩)
  · exact cluster_legal hM hc th st hok hf cl
  · exact hf a.1
  · have h32 := FH.R6.CN.S32 hM hc th hok st a.2
    refine Legal.choose (fun _ => ?_) fun _ => Legal.choose (fun _ => ?_) fun _ => ?_
    · intro ω G θ s hn
      have h0 : (f.lab a.1).val ω G θ.1 θ.2 ≠ 0 := fun h => hn (by
        change (f.lab a.1).val ω G θ.1 θ.2 * _ = 0
        rw [h,zero_mul])
      refine ⟨hok.mono _ _ _ h32 (hf a.1 _ _ _ _ h0).1, ?_⟩
      intro i z hz _
      exact (FH.R6.CN.El.of hM hc th st a.1 a.2).S ((st.lab a.1).1.inside _ z hz)
    · intro ω G θ s hn
      have h0 : (f.lab a.1).val ω G θ.1 s ≠ 0 := fun h => hn (by
        change (f.lab a.1).val ω G θ.1 s * _ = 0
        rw [h,zero_mul])
      exact ⟨hok.mono _ _ _ h32 (hf a.1 _ _ _ _ h0).1, (hf a.1 _ _ _ _ h0).2⟩
    · intro ω G θ s _
      exact ⟨hok.mono _ _ _ (Finset.empty_subset _) hok.empty, fun i => i.elim⟩

/-- what the one-label argument supplies for the labels of a stage -/
structure Costs (ok : Finset M.Cell → ML M → Prop) (W : InnerJ α M) (P : PotJ α U) (f : FamJ α F)
    (κ r b s E : ℝ) (D u j : ℕ) : Prop where
  bound : ∀ a, Bound κ (liftA s (F.lab a)).A (f.lab a)
  corr : Corr W P f r b s D u
  absolute : ∀ a : {a // Elig u (F.lab a)}, ∀ᵐ q ∂M.trLaw (F.lab a.1).anchor r (M.nT 0 r),
    ∀ ω G, ¬ M.has (M.B (F.lab a.1).anchor (4*r)) G →
      ∑ i, (trialJ W P (f.lab a.1) q i ω G).nm ≤ r^D * (liftA s (F.lab a.1)).book b
  E0 : 0 ≤ E
  res : ∀ a : {a // Elig u (F.lab a)}, ∀ᵐ q ∂M.trLaw (F.lab a.1).anchor r (M.nT 0 r),
    ∀ i ω G, (resJ W P f r u j (q.2 i) ω G).nm ≤ E

variable {κ b s E : ℝ} {D : ℕ}

theorem exp_kE (κ : ℝ) {n : ℕ} (x : Fin n → ℕ) :
    Real.exp (-((κ-1/2)*((∑ i, x i : ℕ):ℝ))) = ∏ i, Real.exp (-((κ-1/2)*(x i:ℝ))) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Nat.cast_sum, Finset.mul_sum]

include hM hc th st in
theorem particle_bound (h : Costs ok W P f κ R b s E D (2^j) j) (p : Particle F (2^j)) :
    Bound κ (cost F R (2^j) D b s p) (particleJ W P f R (2^j) b p) := by
  cases p with
  | inl a => exact h.bound a
  | inr a =>
    have hR := (FH.R6.Rj0 hc th.h1 j).le
    have nn : 0 ≤ cost F R (2^j) D b s (.inr a) :=
      mul_nonneg (pow_nonneg hR _) (mul_nonneg (h.bound a.1).1 (Real.exp_pos _).le)
    refine ⟨nn, ae_of_all _ fun θ t _ ω G => ?_⟩
    change (-correctionJ W P (f.lab a.1) R ω G).nm ≤ cost F R (2^j) D b s (.inr a) *
      Real.exp (-((κ-1/2)*((M.kE ∅ : ℕ):ℝ))) * ∏ i : Empty, _
    rw [hM.balg.k0, Jet.nm_neg]
    simpa using h.corr a ω G

include hM hc th st in
set_option maxHeartbeats 1000000 in
theorem cluster_bound (h : Costs ok W P f κ R b s E D (2^j) j) (cl : CIx F R (2^j)) :
    Bound κ ((cl.1.1.factorial:ℝ)⁻¹ * ∏ i, cost F R (2^j) D b s (cl.1.2 i)) (clusterJ W P f R (2^j) b cl) := by
  let p := cl.1.2
  let L := fun i => (p i).asLabel U F R (2^j) b
  have hp := fun i => particle_bound hM hc th st h (p i)
  have c0 : ∀ i, 0 ≤ cost F R (2^j) D b s (p i) := fun i => (hp i).1
  haveI : ∀ i, IsProbabilityMeasure (L i).π₀ := fun i => by
    show IsProbabilityMeasure ((p i).asLabel U F R (2^j) b).π₀
    cases p i with
    | inl a => exact (st.lab a).1.prob
    | inr a => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  refine ⟨mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => c0 i), ?_⟩
  have ae : ∀ᵐ θ ∂Measure.pi (fun i => (L i).π₀), ∀ i, ∀ t : (L i).Smp,
      (∀ k, TCl ((L i).x k) ((L i).r k) (t k)) → ∀ ω G,
      ((particleJ W P f R (2^j) b (p i)).val ω G (θ i) t).nm ≤ cost F R (2^j) D b s (p i) *
        Real.exp (-((κ-1/2)*M.kE ((L i).marks (θ i)))) * (L i).ind ω G t :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (L i).π₀) i).ae (hp i).2
  refine ae.mono fun θ hθ t ht ω G => ?_
  change (Jet.base (cl.1.1.factorial:ℂ)⁻¹ *
      ∏ i, (particleJ W P f R (2^j) b (p i)).val ω G (θ i) (fun k => t ⟨i,k⟩)).nm ≤
    _ * Real.exp (-((κ-1/2)*M.kE (Finset.univ.biUnion fun i => (L i).marks (θ i)))) *
      ∏ a : (Σ i, (L i).nF), M.fail 0 (t a) ω G
  rw [Jet.nm_scale, FH.R6.CN.kE_union hM.balg _ (orig_marks st cl θ), exp_kE,
    ← Finset.univ_sigma_univ, Finset.prod_sigma]
  have e : ‖((cl.1.1.factorial:ℂ))⁻¹‖ = (cl.1.1.factorial:ℝ)⁻¹ := by simp
  rw [e, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine (Jet.nm_prod _ _).trans (Finset.prod_le_prod (fun i _ => Jet.nm_nn _) fun i _ => ?_)
  rw [← mul_assoc]
  exact hθ i (fun k => t ⟨i,k⟩) (fun k => ht ⟨i,k⟩) ω G

theorem failed_bound {A : ℝ} (hL : Ok5 mG agree c.κ (c.del R₀ j) L) (h : Bound κ A H) (r : ℝ) (u : ℕ) :
    Bound κ A (failedJ r u H) := by
  haveI := fun i => (hL.tri i).1
  haveI := hL.prob
  refine ⟨h.1, ?_⟩
  have good : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
      ∀ i, TCl (L.x i) (L.r i) (t i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i =>
      M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hL.tri i).2
  have h1 := Measure.quasiMeasurePreserving_fst (μ := L.π₀)
    (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) |>.ae h.2
  have h2 := Measure.quasiMeasurePreserving_snd (μ := L.π₀)
    (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) |>.ae good
  change ∀ᵐ θ ∂(L.π₀.prod _), _
  filter_upwards [h1,h2] with θ a b t _ ω G
  change (H.val ω G θ.1 θ.2 * Jet.base (M.fail 0 (t ()) ω G : ℂ)).nm ≤
    A * Real.exp (-((κ-1/2)*M.kE (L.marks θ.1))) * ∏ i : Unit, M.fail 0 (t i) ω G
  have f0 : 0 ≤ M.fail 0 (t ()) ω G := by rcases FH.R6.fail01 (g:=0) (t ()) ω G with h | h <;> rw [h] <;> norm_num
  rw [Fintype.prod_unique]
  refine (Jet.nm_mul _ _).trans ?_
  rw [Jet.nm_base, Complex.norm_real, Real.norm_of_nonneg f0]
  refine mul_le_mul_of_nonneg_right ((a θ.2 b ω G).trans ?_) f0
  exact mul_le_of_le_one_right (mul_nonneg h.1 (Real.exp_pos _).le) (FH.R6.ind01 L ω G _).2

theorem trueRes_bound {A : ℝ} {r : ℝ} {u : ℕ} (hL : Ok5 mG agree c.κ (c.del R₀ j) L) (h : Bound κ A H)
    (hE : 0 ≤ E) [IsProbabilityMeasure (M.trLaw L.anchor r (M.nT 0 r))]
    (hr : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ i ω G, (resJ W P f r u j (q.2 i) ω G).nm ≤ E) (e : ℝ) :
    Bound κ (A*E) (trueResJ W P f r u j e H) := by
  haveI := hL.prob
  refine ⟨mul_nonneg h.1 hE, ?_⟩
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := L.π₀) (ν := M.trLaw L.anchor r (M.nT 0 r))).ae h.2
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := L.π₀) (ν := M.trLaw L.anchor r (M.nT 0 r))).ae hr
  change ∀ᵐ θ ∂(L.π₀.prod _), _
  filter_upwards [h1,h2] with θ a b t ht ω G
  change (H.val ω G θ.1 t * ∑ i, Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) *
      resJ W P f r u j (θ.2.2 i) ω G).nm ≤ A*E * Real.exp (-((κ-1/2)*M.kE (L.marks θ.1))) * L.ind ω G t
  have hs : (∑ i, Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) *
      resJ W P f r u j (θ.2.2 i) ω G).nm ≤ E := by
    refine (Jet.nm_sum _ _).trans ?_
    have I0 (i) : 0 ≤ M.I 0 (θ.2.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (θ.2.2 l) ω G) := by
      refine mul_nonneg ?_ (Finset.prod_nonneg fun l _ => ?_)
      · rcases FH.R6.I01 (g:=0) (θ.2.2 i) ω G with h | h <;> rw [h] <;> norm_num
      · rcases FH.R6.I01 (g:=0) (θ.2.2 l) ω G with h | h <;> rw [h] <;> norm_num
    calc _ ≤ ∑ i, (M.I 0 (θ.2.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (θ.2.2 l) ω G)) * E := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Jet.nm_scale]
          have ee : (M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G =
              ((M.I 0 (θ.2.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (θ.2.2 l) ω G) : ℝ) : ℂ) := by
            unfold earlier; push_cast; rfl
          rw [ee, Complex.norm_real, Real.norm_of_nonneg (I0 i)]
          exact mul_le_mul_of_nonneg_left (b i ω G) (I0 i)
      _ ≤ 1 * E := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (FH.R5.first_le _ fun i => FH.R6.I01 _ _ _) hE
      _ = E := one_mul E
  calc _ ≤ _ := Jet.nm_mul _ _
    _ ≤ (A * Real.exp (-((κ-1/2)*M.kE (L.marks θ.1))) * L.ind ω G t) * E :=
        mul_le_mul (a t ht ω G) hs (Jet.nm_nn _) ((Jet.nm_nn _).trans (a t ht ω G))
    _ = _ := by ring

theorem dumRes_bound {B : ℝ} {r : ℝ} {u : ℕ} (hk : M.kE ∅ = 0) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (ha : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ ω G, ¬ M.has (M.B L.anchor (4*r)) G →
      ∑ i, (trialJ W P H q i ω G).nm ≤ B)
    (hr : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ i ω G, (resJ W P f r u j (q.2 i) ω G).nm ≤ E) (e : ℝ) :
    Bound κ (B*E) (dumResJ W P f r u j b e H) := by
  refine ⟨mul_nonneg hB hE, ?_⟩
  change ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), _
  filter_upwards [ha,hr] with q a h t _ ω G
  change (excludeJ L r G (-∑ i, trialJ W P H q i ω G * resJ W P f r u j (q.2 i) ω G)).nm ≤
    B*E * Real.exp (-((κ-1/2)*((M.kE ∅ : ℕ):ℝ))) * ∏ i : Empty, _
  rw [hk]
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty]
  unfold excludeJ
  split_ifs with he
  · rw [Jet.nm_zero]; exact mul_nonneg hB hE
  · rw [Jet.nm_neg]
    refine (Jet.nm_sum _ _).trans ?_
    calc _ ≤ ∑ i, (trialJ W P H q i ω G).nm * E := Finset.sum_le_sum fun i _ =>
          (Jet.nm_mul _ _).trans (mul_le_mul_of_nonneg_left (h i ω G) (Jet.nm_nn _))
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (a ω G he) hE

include hM hc th st hok in
/-- **every new label at the cost `need`** -/
theorem fam_bound (h : Costs ok W P f κ R b s E D (2^j) j) (e : ℝ) :
    ∀ a, Bound κ (need U F R (2^j) j D b e s E a) ((newFamJ W P f R (2^j) j b e).lab a) := by
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  rintro (cl | a | ⟨k,a⟩)
  · exact cluster_bound hM hc th st h cl
  · exact h.bound a.1
  · haveI := (FH.R6.CN.tr_ok hM hc th st (F.lab a.1).anchor (M.nT 0 R)).1
    refine Bound.choose (fun hk => ?_) fun hk => Bound.choose (fun hk' => ?_) fun hk' => ?_
    · simp only [need, if_pos hk]
      exact failed_bound (st.lab a.1).1 (h.bound a.1) _ _
    · simp only [need, if_neg hk, if_pos hk']
      exact trueRes_bound (st.lab a.1).1 (h.bound a.1) h.E0 (h.res a) _
    · simp only [need, if_neg hk, if_neg hk']
      exact dumRes_bound hM.balg.k0 (mul_nonneg (pow_nonneg hR _)
        (mul_nonneg (h.bound a.1).1 (Real.exp_pos _).le)) h.E0 (h.absolute a) (h.res a) _

#print axioms fam_legal
#print axioms fam_bound
end FH.W13.L
