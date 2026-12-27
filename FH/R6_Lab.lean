/-
FH.R6_Lab: **"All new labels satisfy (C3)"** (Proposition C.10, l. 1194 ff.) for the class `Mod6`: every label of the new family is a label in the sense `Ok5` on the smaller disc. Copy of FH.R5_Lab with the class `Mod6`. No axioms, no `sorry`.
-/
import FH.R6_V
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
theorem Ok5.anti {κ δ δ' : ℝ} (h : δ' ≤ δ) {L : Label M g} (hL : Ok5 mG agree κ δ L) : Ok5 mG agree κ δ' L := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  exact ⟨hL.conn, hL.m1, hL.prob, hL.inside, hL.res, hL.dis, hL.A0, hL.tri, ⟨gd, h1, h2, fun θ hθ s hs => ⟨(h3 θ hθ s hs).1, fun ω G y hy => (h3 θ hθ s hs).2.1 ω G y (hy.trans h),
    fun ω G => ((h3 θ hθ s hs).2.2.1 ω G).mono (Metric.ball_subset_ball h), (h3 θ hθ s hs).2.2.2⟩⟩, hL.mm⟩
theorem hol_prod {ι : Type*} (s : Finset ι) (f : ι → Fld → ℂ) {X : Set Fld} (h : ∀ i ∈ s, DifferentiableOn ℂ (f i) X) : DifferentiableOn ℂ (fun y => ∏ i ∈ s, f i y) X := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
/-! ## unions -/
theorem conn_union {n : ℕ} (hn : 0 < n) (X : Fin n → Finset M.Cell) (h : ∀ i, M.conn (X i)) (hc : ∀ i j, Relation.ReflTransGen (fun a b => ¬ Disjoint (X a) (X b)) i j) : M.conn (Finset.univ.biUnion X) := by
  have lift : ∀ i x y, Relation.ReflTransGen (fun u v => v ∈ X i ∧ M.touch u v) x y → Relation.ReflTransGen (fun u v => v ∈ Finset.univ.biUnion X ∧ M.touch u v) x y := fun i x y h =>
    h.mono fun u v h => ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h.1⟩, h.2⟩
  constructor
  · obtain ⟨x, hx⟩ := (h ⟨0, hn⟩).1
    exact ⟨x, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩⟩
  · intro x hx y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hy
    have key : ∀ k, Relation.ReflTransGen (fun a b => ¬ Disjoint (X a) (X b)) i k → ∀ y ∈ X k, Relation.ReflTransGen (fun u v => v ∈ Finset.univ.biUnion X ∧ M.touch u v) x y := by
      intro k h'
      induction h' with
      | refl => exact fun y hy => lift i _ _ ((h i).2 x hi y hy)
      | tail _ h2 ih =>
        rename_i a b _
        intro y hy
        obtain ⟨w, w1, w2⟩ := Finset.not_disjoint_iff.1 h2
        exact (ih w w1).trans (lift b _ _ ((h b).2 w w2 y hy))
    exact key k (hc i k) y hk
theorem kE_union (hb : Balg M) {n : ℕ} (G : Fin n → ML M) (h : ∀ i k, i ≠ k → Disjoint (G i) (G k)) : M.kE (Finset.univ.biUnion G) = ∑ i, M.kE (G i) := by
  have : ∀ I : Finset (Fin n), M.kE (I.biUnion G) = ∑ i ∈ I, M.kE (G i) := fun I => by
    induction I using Finset.induction_on with
    | empty => simpa using hb.k0
    | insert i I hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi, hb.kadd _ _ ((Finset.disjoint_biUnion_right _ _ _).2 fun k hk => h i k fun e => hi (e ▸ hk)), ih]
  exact this _
theorem un_meas (hM : Mod6 M mG Ki ok g agree c C₅ R₀) {α : Type*} [MeasurableSpace α] {n : ℕ} (G : Fin n → α → ML M) (h : ∀ i, Measurable (G i)) : Measurable fun a => Finset.univ.biUnion fun i => G i a := by
  have : ∀ I : Finset (Fin n), Measurable fun a => I.biUnion fun i => G i a := fun I => by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.biUnion_empty]; exact measurable_const
    | insert i I hi ih => simp only [Finset.biUnion_insert]; exact hM.mx.un.comp ((h i).prodMk ih)
  exact this _

-- only for the speed of unification
attribute [local irreducible] FH.C.resF FH.C.GAi FH.C.GA
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : Start5 mG ok agree c R₀ j U F)
include hM hc th hk st
local notation "RR" => c.Rj R₀ j
local notation "δ'" => c.del R₀ (j + 1)
theorem S32 {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : (F.lab a).S ⊆ M.B (F.lab a).anchor (32 * RR) :=
  (El.of hM hc th st a ha).S.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))
theorem conn32 (b : M.Pt) : M.conn (M.B b (32 * RR)) := hM.bconn _ _ (by linarith [Rj1 hc th.h1 j])
/-- a particle as a label -/
theorem part_ok (p : Particle F (2 ^ j)) : Ok5 mG agree c.κ δ' (p.asLabel U F RR (2 ^ j) c.c₀) := by
  have R0 := Rj0 hc th.h1 j
  rcases p with a | a
  · exact Ok5.anti (del_mon hc th.h1 (Nat.le_succ j)) (st.lab a).1
  · have hE := El.of hM hc th st a.1 a.2
    have b0 : 0 ≤ (F.lab a.1).book c.c₀ := book0 hE.o.A0 _
    refine ⟨conn32 hM hc th hk st _, hE.o.m1, Measure.dirac.isProbabilityMeasure, fun _ z hz => absurd hz (Finset.notMem_empty z), fun i => i.elim, fun i => i.elim, mul_nonneg (by positivity) b0, fun i => i.elim,
      ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun y => ⟨fun p => -GA U (F.lab a.1) RR y p.1.1 p.1.2, ((GA_meas hM hc th st hE y).comp measurable_fst).neg, fun _ _ _ _ _ _ => rfl⟩, fun θ _ s _ => ⟨fun p q y hs => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩, measurable_const⟩
    · exact congrArg Neg.neg (GA_reads hM hc th st hE (Same.mono hM (hM.bgeo.mono _ _ _ (by linarith)) hs) y)
    · show ‖-GA U (F.lab a.1) RR y ω G‖ ≤ dA RR c.c₀ (F.lab a.1) * Real.exp (-(c.κ * (M.kE ∅ : ℕ))) * ∏ i : Empty, _
      rw [norm_neg, hM.balg.k0, Fintype.prod_empty]; simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact GA_le hM hc th hk st hE hy
    · exact (GA_hol hM hc th hk st hE ω G).neg
    · show (-GA U (F.lab a.1) RR _ ω G).im = 0
      rw [Complex.neg_im, GA_real hM hc th st hE ω G y, neg_zero]
set_option maxHeartbeats 2000000 in
/-- **kind 1** -/
theorem clus_ok (cl : CIx F RR (2 ^ j)) : Ok5 mG agree c.κ δ' (cluster U F RR (2 ^ j) c.c₀ cl) := by
  obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
  let P : Fin n → Label M g := fun i => (p i).asLabel U F RR (2 ^ j) c.c₀
  have hP : ∀ i, Ok5 mG agree c.κ δ' (P i) := fun i => part_ok hM hc th hk st (p i)
  have sub : ∀ i, (P i).S ⊆ tS RR (2 ^ j) (p i).lab := fun i => by
    show ((p i).asLabel U F RR (2 ^ j) c.c₀).S ⊆ _
    rcases p i with a | a
    · show (F.lab a).S ⊆ tS RR (2 ^ j) (F.lab a)
      unfold tS; split
      · next e => exact S32 hM hc th hk st e
      · exact Finset.Subset.refl _
    · show M.B (F.lab a.1).anchor (32 * RR) ⊆ tS RR (2 ^ j) (F.lab a.1)
      unfold tS; rw [if_pos a.2]
  have ct : ∀ i, M.conn (tS RR (2 ^ j) (p i).lab) := fun i => by
    unfold tS; split
    · exact conn32 hM hc th hk st _
    · rcases p i with a | a
      · exact (st.lab a).1.conn
      · exact (st.lab a.1).1.conn
  have sub' : ∀ i, (P i).S ⊆ Finset.univ.biUnion fun i => tS RR (2 ^ j) (p i).lab := fun i => (sub i).trans (Finset.subset_biUnion_of_mem (fun i => tS RR (2 ^ j) (p i).lab) (Finset.mem_univ i))
  -- a dummy has no marks and no flags
  have dm : ∀ i, (p i).tru = false → (∀ θ, (P i).marks θ = ∅) ∧ IsEmpty (P i).nF := fun i h => by
    have aux : ∀ q : Particle F (2 ^ j), q.tru = false → (∀ θ, (q.asLabel U F RR (2 ^ j) c.c₀).marks θ = ∅) ∧ IsEmpty (q.asLabel U F RR (2 ^ j) c.c₀).nF := by
      rintro (a | a) h
      · cases h
      · exact ⟨fun _ => rfl, inferInstanceAs (IsEmpty Empty)⟩
    exact aux _ h
  have tS' : ∀ i, (p i).tru = true → (P i).S = (p i).lab.S := fun i h => by
    have aux : ∀ q : Particle F (2 ^ j), q.tru = true → (q.asLabel U F RR (2 ^ j) c.c₀).S = q.lab.S := by
      rintro (a | a) h
      · rfl
      · cases h
    exact aux _ h
  have mdj : ∀ θ : ∀ i, (P i).Θ₀, ∀ i k, i ≠ k → Disjoint ((P i).marks (θ i)) ((P k).marks (θ k)) := fun θ i k hik => by
    by_cases h1 : (p i).tru = true
    · by_cases h2 : (p k).tru = true
      · have d := hdj i k hik h1 h2
        change Disjoint (p i).lab.S (p k).lab.S at d
        rw [← tS' i h1, ← tS' k h2] at d
        exact Finset.disjoint_left.2 fun z h3 h4 => Finset.disjoint_left.1 d ((hP i).inside _ z h3) ((hP k).inside _ z h4)
      · rw [(dm k (by simpa using h2)).1]; exact Finset.disjoint_empty_right _
    · rw [(dm i (by simpa using h1)).1]; exact Finset.disjoint_empty_left _
  haveI := fun i => (hP i).prob
  choose gd g1 g2 g3 using fun i => (hP i).gd
  have nf : 0 ≤ ((n.factorial : ℝ)⁻¹) := by positivity
  refine ⟨conn_union (lt_of_lt_of_le two_pos hn) _ ct hcon, ?_, Measure.pi.instIsProbabilityMeasure _, ?_, fun a => ((hP a.1).res a.2).trans (sub' a.1), ?_, mul_nonneg nf (Finset.prod_nonneg fun i _ => (hP i).A0), fun a => (hP a.1).tri a.2,
    ⟨fun θ => ∀ i, gd i (θ i), ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (P i).π₀) i).ae (g1 i), fun y => ?_, fun θ hθ s hs => ⟨fun q q' y h => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩, ?_⟩
  · show 1 ≤ ∑ i, (P i).m
    exact ((hP ⟨0, lt_of_lt_of_le two_pos hn⟩).m1).trans (Finset.single_le_sum (f := fun i => (P i).m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · intro θ z hz
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact sub' i ((hP i).inside _ z hi)
  · rintro ⟨i, a⟩ ⟨k, b⟩ hne
    by_cases hik : i = k
    · subst hik; exact (hP i).dis a b fun e => hne (e ▸ rfl)
    · have h1 : (p i).tru = true := by by_contra h; exact (dm i (by simpa using h)).2.elim a
      have h2 : (p k).tru = true := by by_contra h; exact (dm k (by simpa using h)).2.elim b
      have d := hdj i k hik h1 h2
      change Disjoint (p i).lab.S (p k).lab.S at d
      rw [← tS' i h1, ← tS' k h2] at d
      exact Finset.disjoint_of_subset_left ((hP i).res a) (Finset.disjoint_of_subset_right ((hP k).res b) d)
  · choose h mh eh using fun i => g2 i y
    refine ⟨fun q => ((n.factorial : ℂ)⁻¹) * ∏ i, h i (q.1, (q.2.1 i, fun k => q.2.2 ⟨i, k⟩)), ?_, fun θ hθ s hs ω G => ?_⟩
    · refine measurable_const.mul (Finset.measurable_prod _ fun i _ => (mh i).comp (measurable_fst.prodMk (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk ?_)))
      exact measurable_pi_lambda _ fun k => (measurable_pi_apply (⟨i, k⟩ : Σ i, (P i).nF)).comp (measurable_snd.comp measurable_snd)
    · show ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y = _
      exact congrArg _ (Finset.prod_congr rfl fun i _ => eh i _ (hθ i) _ (fun k => hs ⟨i, k⟩) ω G)
  · show ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f q.1 q.2 (θ i) (fun k => s ⟨i, k⟩) y = ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f q'.1 q'.2 (θ i) (fun k => s ⟨i, k⟩) y
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (g3 i _ (hθ i) _ fun k => hs ⟨i, k⟩).1 q q' y (Same.mono hM (sub' i) h))
  · show ‖((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y‖ ≤ ((n.factorial : ℝ)⁻¹) * (∏ i, (P i).A) * Real.exp (-(c.κ * (M.kE (Finset.univ.biUnion fun i => (P i).marks (θ i)) : ℕ))) *
      ∏ a : Σ i, (P i).nF, M.fail g (s a) ω G
    rw [kE_union hM.balg _ (mdj θ), Fintype.prod_sigma, norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
    have e : Real.exp (-(c.κ * ((∑ i, M.kE ((P i).marks (θ i)) : ℕ) : ℝ))) = ∏ i, Real.exp (-(c.κ * M.kE ((P i).marks (θ i)))) := by
      rw [← Real.exp_sum]; push_cast; rw [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [e, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_) nf
    rw [← mul_assoc]
    exact (g3 i _ (hθ i) _ fun k => hs ⟨i, k⟩).2.1 ω G y hy
  · show DifferentiableOn ℂ (fun y => ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y) _
    refine (differentiableOn_const _).mul (hol_prod _ _ fun i _ => (g3 i _ (hθ i) _ fun k => hs ⟨i, k⟩).2.2.1 ω G)
  · show (((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) _).im = 0
    refine im_mul ?_ (im_prod _ _ fun i _ => (g3 i _ (hθ i) _ fun k => hs ⟨i, k⟩).2.2.2 ω G y)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; exact Complex.ofReal_im _
  · show Measurable fun θ : ∀ i, (P i).Θ₀ => Finset.univ.biUnion fun i => (P i).marks (θ i)
    exact un_meas hM (fun i (θ : ∀ i, (P i).Θ₀) => (P i).marks (θ i)) fun i => (hP i).mm.comp (measurable_pi_apply i)
omit hk in
/-- the test of a trial about `b` is read in `B(b,4R)` -/
theorem I_reads {b : M.Pt} {Q : M.Cb} (hQ : TC M b RR Q) {p q : M.Hist × ML M} (h : Same M agree (M.B b (32 * RR)) p q) : M.I g Q p.1 p.2 = M.I g Q q.1 q.2 := by
  unfold PM.I
  rw [hM.loc Q (M.B b (32 * RR)) p q ((cells_in hM hc th hQ).trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))) h]
omit hk in
theorem fail_reads {b : M.Pt} {n : ℕ} {q : Tr M n} (hq : TCl b RR q) {p p' : M.Hist × ML M} (h : Same M agree (M.B b (32 * RR)) p p') : M.fail g q p.1 p.2 = M.fail g q p'.1 p'.2 := by
  have : ∀ i, M.adm g (q.2 i) (M.ext (q.2 i) p.1 p.2) = M.adm g (q.2 i) (M.ext (q.2 i) p'.1 p'.2) := fun i =>
    hM.loc (q.2 i) (M.B b (32 * RR)) p p' ((cells_in hM hc th (hq i)).trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))) h
  unfold PM.fail; simp only [this]
/-- **kind 3** -/
theorem fail_ok {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : Ok5 mG agree c.κ δ' (failed RR (2 ^ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have hE : El mG ok agree c R₀ j L := El.of hM hc th st a ha
  have o : Ok5 mG agree c.κ δ' L := Ok5.anti (del_mon hc th.h1 (Nat.le_succ j)) (st.lab a).1
  obtain ⟨gd, h1, h2, h3⟩ := o.gd
  refine ⟨conn32 hM hc th hk st _, o.m1.trans (Nat.le_add_right _ _), pi_prob o, fun θ z hz => S32 hM hc th hk st ha (o.inside _ z hz), fun _ => hM.bgeo.mono _ _ _ (by show 16 * RR ≤ 32 * RR; linarith), fun i k h => absurd (Subsingleton.elim (α := Unit) i k) h, o.A0,
    fun _ => tr_ok hM hc th st _ _, ⟨Gd L gd, Gd_ae o h1, fun y => ?_, fun θ hθ s hs => ⟨fun p q y h => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩, o.mm.comp measurable_fst⟩
  · obtain ⟨h, mh, eh⟩ := h2 y
    refine ⟨fun q => h (q.1, q.2.1) * ((M.fail g (q.2.2 ()) q.1.1 q.1.2 : ℝ) : ℂ), ?_, fun θ hθ s hs ω G => by show L.f ω G θ.1 θ.2 y * _ = _; rw [eh θ.1 hθ.1 θ.2 hθ.2]; rfl⟩
    refine (mh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (Complex.measurable_ofReal.comp ?_)
    have m : Measurable fun q : (M.Hist × ML M) × L.Θ × (Unit → Tr M (M.nT g RR)) => (q.2.2 (), q.1) := ((measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst
    exact (failm hM (M.nT g RR)).comp m
  · show L.f p.1 p.2 θ.1 θ.2 y * _ = L.f q.1 q.2 θ.1 θ.2 y * _
    rw [(h3 _ hθ.1 _ hθ.2).1 p q y (Same.mono hM (S32 hM hc th hk st ha) h), fail_reads hM hc th st (hs ()) h]
  · show ‖L.f ω G θ.1 θ.2 y * ((M.fail g (s ()) ω G : ℝ) : ℂ)‖ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ.1))) * ∏ i : Unit, M.fail g (s i) ω G
    rw [norm_mul, Fintype.prod_unique, Complex.norm_real]
    have f0 : 0 ≤ M.fail g (s ()) ω G := by rcases fail01 (g := g) (s ()) ω G with h | h <;> rw [h] <;> norm_num
    rw [Real.norm_of_nonneg f0]
    refine mul_le_mul_of_nonneg_right (((h3 _ hθ.1 _ hθ.2).2.1 ω G y hy).trans (mul_le_of_le_one_right (mul_nonneg o.A0 (Real.exp_pos _).le) (ind01 L ω G θ.2).2)) f0
  · exact ((h3 _ hθ.1 _ hθ.2).2.2.1 ω G).mul (differentiableOn_const _)
  · exact im_mul ((h3 _ hθ.1 _ hθ.2).2.2.2 ω G y) (Complex.ofReal_im _)
theorem eps0 : 0 ≤ c.eps R₀ j := by have := hc.pos.2.2.2.2; have := Rj0 hc th.h1 j; unfold Cst.eps; positivity
theorem mr4 (y : Fld) (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => ∑ i, ((M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (p.1.2 l) p.2.1 p.2.2 : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => M.I g (p.1.2 i) p.2.1 p.2.2 := fun i => (Im hM).comp (mq i)
  have a2 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := fun i => (res_meas hM hc th hk st y).comp (mq i)
  have a3 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => ((M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) := fun i => Complex.measurable_ofReal.comp (a1 i)
  have a4 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => ((1 - M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) := fun i => Complex.measurable_ofReal.comp (measurable_const.sub (a1 i))
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul (Measurable.mul (a3 i) ?_) (a2 i)
  exact Finset.measurable_prod _ fun l _ => a4 l
theorem mr5 {L : Label M g} (hE : El mG ok agree c R₀ j L) (y : Fld) (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => -∑ i, GAi U L y p.1 i p.2.1 ∅ * resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have m2 : Measurable fun q : Tr M n × M.Hist × ML M => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => GAi U L y p.1 i p.2.1 ∅ := fun i => (GAi_meas hM st hE y i ∅).comp m2
  have a2 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := fun i => (res_meas hM hc th hk st y).comp (mq i)
  refine Measurable.neg (Finset.measurable_sum _ fun i _ => Measurable.mul (a1 i) (a2 i))
set_option maxHeartbeats 2000000 in
/-- **kind 4** -/
theorem tru_ok (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : Ok5 mG agree c.κ δ' (trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have o : Ok5 mG agree c.κ δ' L := Ok5.anti (del_mon hc th.h1 (Nat.le_succ j)) (st.lab a).1
  have e0 := eps0 hM hc th hk st
  obtain ⟨gd, h1, h2, h3⟩ := o.gd
  haveI := o.prob
  have T := tr_ok hM hc th st L.anchor (M.nT g RR)
  haveI := T.1
  refine ⟨conn32 hM hc th hk st _, o.m1.trans (Nat.le_add_right _ _), inferInstanceAs (IsProbabilityMeasure (L.π₀.prod (M.trLaw L.anchor RR _))), fun θ z hz => S32 hM hc th hk st ha (o.inside _ z hz), fun i => (o.res i).trans (S32 hM hc th hk st ha), o.dis, mul_nonneg o.A0 e0,
    o.tri, ⟨fun θ => gd θ.1 ∧ TCl L.anchor RR θ.2, (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae T.2), fun y => ?_, fun θ hθ s hs => ⟨fun p q y h => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩, o.mm.comp measurable_fst⟩
  · obtain ⟨h, mh, eh⟩ := h2 y
    refine ⟨fun q => h (q.1, (q.2.1.1, q.2.2)) * ∑ i, ((M.I g (q.2.1.2.2 i) q.1.1 q.1.2 : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2.1.2.2 l) q.1.1 q.1.2 : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (q.2.1.2.2 i) y q.1.1 q.1.2, ?_, fun θ hθ s hs ω G => by
      show L.f ω G θ.1 s y * _ = _; rw [eh θ.1 hθ.1 s hs]⟩
    have m1 : Measurable fun q : (M.Hist × ML M) × (L.Θ₀ × Tr M (M.nT g RR)) × L.Smp => (q.1, (q.2.1.1, q.2.2)) := measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    have m2 : Measurable fun q : (M.Hist × ML M) × (L.Θ₀ × Tr M (M.nT g RR)) × L.Smp => (q.2.1.2, q.1) := (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst
    have h1' := mh.comp m1
    have h2' := (mr4 hM hc th hk st y (M.nT g RR)).comp m2
    refine Measurable.mul ?_ ?_
    · exact h1'
    · exact h2'
  · show L.f p.1 p.2 θ.1 s y * _ = L.f q.1 q.2 θ.1 s y * _
    rw [(h3 _ hθ.1 _ hs).1 p q y (Same.mono hM (S32 hM hc th hk st ha) h)]
    have e1 : ∀ i, M.I g (θ.2.2 i) p.1 p.2 = M.I g (θ.2.2 i) q.1 q.2 := fun i => I_reads hM hc th st (hθ.2 i) h
    have e2 : ∀ i, resF U F RR (2 ^ j) j (θ.2.2 i) y p.1 p.2 = resF U F RR (2 ^ j) j (θ.2.2 i) y q.1 q.2 := fun i => res_reads hM hc th hk st (hθ.2 i) h y
    simp only [e1, e2]
  · show ‖L.f ω G θ.1 s y * ∑ i, ((M.I g (θ.2.2 i) ω G : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (θ.2.2 l) ω G : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (θ.2.2 i) y ω G‖ ≤ L.A * c.eps R₀ j * Real.exp (-(c.κ * M.kE (L.marks θ.1))) * L.ind ω G s
    have b1 := (h3 _ hθ.1 _ hs).2.1 ω G y hy
    have b2 : ‖∑ i, ((M.I g (θ.2.2 i) ω G : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (θ.2.2 l) ω G : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (θ.2.2 i) y ω G‖ ≤ c.eps R₀ j := by
      have I0 : ∀ i, 0 ≤ M.I g (θ.2.2 i) ω G ∧ 0 ≤ 1 - M.I g (θ.2.2 i) ω G := fun i => by rcases I01 (g := g) (θ.2.2 i) ω G with h | h <;> rw [h] <;> norm_num
      calc _ ≤ ∑ i, (M.I g (θ.2.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I g (θ.2.2 l) ω G)) * c.eps R₀ j := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (I0 i).1]
            have : ∏ l ∈ Finset.univ.filter (· < i), ‖((1 - M.I g (θ.2.2 l) ω G : ℝ) : ℂ)‖ = ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I g (θ.2.2 l) ω G) := Finset.prod_congr rfl fun l _ => by
              rw [Complex.norm_real, Real.norm_of_nonneg (I0 l).2]
            rw [this]
            exact mul_le_mul_of_nonneg_left (res_le hM hc th hk st h4 (hθ.2 i) hy ω G) (mul_nonneg (I0 i).1 (Finset.prod_nonneg fun l _ => (I0 l).2))
        _ = (∑ i, M.I g (θ.2.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I g (θ.2.2 l) ω G)) * c.eps R₀ j := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * c.eps R₀ j := mul_le_mul_of_nonneg_right (first_le _ fun i => I01 _ _ _) e0
        _ = _ := one_mul _
    rw [norm_mul]
    calc _ ≤ L.A * Real.exp (-(c.κ * M.kE (L.marks θ.1))) * L.ind ω G s * c.eps R₀ j := mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
      _ = _ := by ring
  · refine ((h3 _ hθ.1 _ hs).2.2.1 ω G).mul (DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).mul (res_hol hM hc th hk st h4 _ ω G))
  · exact im_mul ((h3 _ hθ.1 _ hs).2.2.2 ω G y) (im_sum _ _ fun i _ => im_mul (im_mul (Complex.ofReal_im _) (im_prod _ _ fun l _ => Complex.ofReal_im _)) (res_real hM hc th hk st _ ω G y))
set_option maxHeartbeats 2000000 in
/-- **kind 5** -/
theorem dum_ok (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : Ok5 mG agree c.κ δ' (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have hE : El mG ok agree c R₀ j L := El.of hM hc th st a ha
  have o : Ok5 mG agree c.κ (c.del R₀ j) L := (st.lab a).1
  have e0 := eps0 hM hc th hk st
  have b0 : 0 ≤ L.book c.c₀ := book0 o.A0 _
  have T := tr_ok hM hc th st L.anchor (M.nT g RR)
  have s4 : M.B L.anchor (4 * RR) ⊆ M.B L.anchor (32 * RR) := hM.bgeo.mono _ _ _ (by linarith)
  refine ⟨conn32 hM hc th hk st _, o.m1.trans (Nat.le_add_right _ _), T.1, fun θ z hz => absurd hz (Finset.notMem_empty z), fun i => i.elim, fun i => i.elim, mul_nonneg (mul_nonneg (by positivity) b0) e0,
    fun i => i.elim, ⟨TCl L.anchor RR, T.2, fun y => ?_, fun q hq s hs => ⟨fun p p' y h => ?_, fun ω G y hy => ?_, fun ω G => ?_, fun ω G y => ?_⟩⟩, measurable_const⟩
  · refine ⟨fun p => if M.has (M.B L.anchor (4 * RR)) p.1.2 then 0 else -∑ i, GAi U L y p.2.1 i p.1.1 ∅ * resF U F RR (2 ^ j) j (p.2.1.2 i) y p.1.1 p.1.2, ?_, fun q hq s hs ω G => ?_⟩
    · refine Measurable.ite ((measurable_snd.comp measurable_fst) (hM.mx.has _)) measurable_const ?_
      have m : Measurable fun p : (M.Hist × ML M) × Tr M (M.nT g RR) × (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) L).Smp => (p.2.1, p.1) := (measurable_fst.comp measurable_snd).prodMk measurable_fst
      have h' := (mr5 hM hc th hk st hE y (M.nT g RR)).comp m
      exact h'
    · show (if M.has (M.B L.anchor (4 * RR)) G then 0 else _) = if M.has (M.B L.anchor (4 * RR)) G then 0 else _
      split_ifs with h
      · rfl
      · refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
        rw [GAi_reads hM hc th st hE hq i (p := (ω, G)) (p' := (ω, ∅)) (same_empty hM h) y]
  · show (if M.has (M.B L.anchor (4 * RR)) p.2 then 0 else _) = if M.has (M.B L.anchor (4 * RR)) p'.2 then 0 else _
    have hs' := Same.mono hM s4 h
    by_cases h1 : M.has (M.B L.anchor (4 * RR)) p.2
    · rw [if_pos h1, if_pos ((Same.has hs').1 h1)]
    · rw [if_neg h1, if_neg fun h' => h1 ((Same.has hs').2 h')]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [GAi_reads hM hc th st hE hq i hs' y, res_reads hM hc th hk st (hq i) h y]
  · show ‖if M.has (M.B L.anchor (4 * RR)) G then 0 else _‖ ≤ dA RR c.c₀ L * c.eps R₀ j * Real.exp (-(c.κ * (M.kE ∅ : ℕ))) * ∏ i : Empty, _
    rw [hM.balg.k0, Fintype.prod_empty]; simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    split_ifs with h
    · rw [norm_zero]; unfold dA; positivity
    · rw [norm_neg]
      refine (C_16_sum (b := L.book c.c₀ * c.eps R₀ j) _ (fun i => ?_) (mul_nonneg b0 e0) (hM.geo.nT g _ (Rj_ge0 hc th.h1 j))).trans (le_of_eq (by unfold dA; ring))
      rw [norm_mul]
      calc _ ≤ 3 * L.book c.c₀ * c.eps R₀ j := mul_le_mul (GAi_le hM hc th hk st hE hq i h hy) (res_le hM hc th hk st h4 (hq i) hy ω G) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  · show DifferentiableOn ℂ (fun y => if M.has (M.B L.anchor (4 * RR)) G then 0 else -∑ i, GAi U L y q i ω G * resF U F RR (2 ^ j) j (q.2 i) y ω G) _
    split_ifs with h
    · exact differentiableOn_const _
    · exact (DifferentiableOn.fun_sum fun i _ => (GAi_hol hM hc th hk st hE hq i h).mul (res_hol hM hc th hk st h4 _ ω G)).neg
  · show (if M.has (M.B L.anchor (4 * RR)) G then 0 else _ : ℂ).im = 0
    split_ifs with h
    · rfl
    · rw [Complex.neg_im, im_sum _ _ fun i _ => im_mul (GAi_real hM st hE q i ω G y) (res_real hM hc th hk st _ ω G y), neg_zero]
/-- **all new labels are labels** -/
theorem new_lab (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) : ∀ a, Ok5 mG agree c.κ δ' ((newFam U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)).lab a) := by
  rintro (cl | a | ⟨k, a⟩)
  · exact clus_ok hM hc th hk st cl
  · exact Ok5.anti (del_mon hc th.h1 (Nat.le_succ j)) (st.lab a.1).1
  · show Ok5 mG agree c.κ δ' (if k = 0 then failed RR (2 ^ j) (F.lab a.1) else if k = 1 then trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a.1) else dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a.1))
    split_ifs
    · exact fail_ok hM hc th hk st a.2
    · exact tru_ok hM hc th hk st h4 a.2
    · exact dum_ok hM hc th hk st h4 a.2
end FH.R6
#print axioms FH.R6.new_lab
