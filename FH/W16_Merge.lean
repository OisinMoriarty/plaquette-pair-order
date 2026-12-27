/-
FH.W16_Merge. **Words over two kinds of letters**: the integral over ordered times of words over `A ⊕ B` is the double integral over
words over `A` and words over `B` (`merge`): there is a measure preserving map `S` that sends a word to its letters of either kind,
with their times. `WM A β`: counting measure in the letters, Lebesgue measure on ordered times in (0,β). From the shuffle of FH.PE_Msr
(`al`), for an auxiliary system without sites. No axioms, no `sorry`.
-/
import FH.PE_Msr
open MeasureTheory FH.AR FH.PE
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical

/-- words with times -/
abbrev Wd (A : Type) := Σ c : (Σ n : ℕ, Fin n → A), (Fin c.1 → ℝ)
def WM (A : Type) (β : ℝ) : Measure (Wd A) := Measure.sum fun c : (Σ n : ℕ, Fin n → A) => ((volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 β)).map (Sigma.mk c)
/-- the list of a word -/
def lw {A : Type} (w : Wd A) : List (ℝ × A) := List.ofFn fun k => (w.2 k, w.1.2 k)

section sub
variable {C1 C2 : Type} {X : C2 → Type} [∀ c, MeasurableSpace (X c)] (φ : C1 → C2) (m : ∀ c, Measure (X c))
def lft (ω : Σ c, X (φ c)) : Σ c, X c := ⟨φ ω.1, ω.2⟩
theorem lft_meas : Measurable (lft (X := X) φ) := sg_meas fun c => mk_m (X := X) (φ c)
theorem lft_map [Countable C2] (hφ : Function.Injective φ) :
    (Measure.sum fun c : C1 => (m (φ c)).map (Sigma.mk (β := fun c => X (φ c)) c)).map (lft φ) =
      (Measure.sum fun c : C2 => (m c).map (Sigma.mk c)).restrict {ω | ω.1 ∈ Set.range φ} := by
  have mR : MeasurableSet {ω : Σ c, X c | ω.1 ∈ Set.range φ} := sg_set fun c => MeasurableSet.const (c ∈ Set.range φ)
  ext E hE
  rw [Measure.map_apply (lft_meas φ) hE, Measure.restrict_apply hE, Measure.sum_apply _ (lft_meas φ hE), Measure.sum_apply _ (hE.inter mR)]
  rw [← hφ.tsum_eq (f := fun c : C2 => (m c).map (Sigma.mk c) (E ∩ {ω : Σ c, X c | ω.1 ∈ Set.range φ}))]
  · refine tsum_congr fun c => ?_
    rw [Measure.map_apply (mk_m (X := fun c => X (φ c)) c) (lft_meas φ hE), Measure.map_apply (mk_m _) (hE.inter mR)]
    congr 1; ext u; simp [lft]
  · intro c hc
    by_contra h
    refine hc ?_
    show (m c).map (Sigma.mk c) (E ∩ {ω : Σ c, X c | ω.1 ∈ Set.range φ}) = 0
    rw [Measure.map_apply (mk_m _) (hE.inter mR)]
    have : Sigma.mk c ⁻¹' (E ∩ {ω : Σ c, X c | ω.1 ∈ Set.range φ}) = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun q => h q.2
    rw [this, measure_empty]
/-- maps back -/
theorem back (hφ : Function.Injective φ) (c0 : Σ c, X (φ c)) :
    ∃ g : (Σ c, X c) → Σ c, X (φ c), Measurable g ∧ ∀ ω, g (lft φ ω) = ω := by
  have key : ∀ (c : C1) (c' : C1) (e : φ c' = φ c) (u : X (φ c)), (⟨c', cast (congrArg X e.symm) u⟩ : Σ c, X (φ c)) = ⟨c, u⟩ := fun c c' e u => by
    obtain rfl := hφ e; rfl
  let g : (Σ c, X c) → Σ c, X (φ c) := fun ω => if h : ∃ c, φ c = ω.1 then ⟨h.choose, cast (congrArg X h.choose_spec.symm) ω.2⟩ else c0
  have g1 : ∀ c (u : X (φ c)), g ⟨φ c, u⟩ = ⟨c, u⟩ := fun c u => by
    have h : ∃ c', φ c' = φ c := ⟨c, rfl⟩
    exact (dif_pos h).trans (key c _ h.choose_spec u)
  refine ⟨g, sg_meas fun c => ?_, fun ω => g1 ω.1 ω.2⟩
  by_cases h : ∃ c', φ c' = c
  · obtain ⟨c', rfl⟩ := h
    have e : (fun u => g ⟨φ c', u⟩) = Sigma.mk (β := fun c => X (φ c)) c' := funext fun u => g1 c' u
    rw [e]; exact mk_m (X := fun c => X (φ c)) c'
  · rw [show (fun u => g ⟨c, u⟩) = fun _ => c0 from funext fun u => dif_neg h]
    exact measurable_const
end sub

theorem WM_simp (A : Type) [Countable A] (β : ℝ) : ∀ᵐ w ∂WM A β, w.2 ∈ Simp w.1.1 β := by
  have m : MeasurableSet {w : Wd A | w.2 ∈ Simp w.1.1 β} := sg_set fun c => simp_meas c.1 β
  unfold WM; rw [Measure.ae_sum_iff]; intro c
  rw [ae_map_iff (mk_m c).aemeasurable m]
  exact ae_restrict_mem (simp_meas _ _)

/-- a system without sites, whose letters are `It` -/
def Y0 (It : Type) [Countable It] : Sys (Fin 0) where
  Λ := Unit
  fin := inferInstance
  dec := inferInstance
  succ := fun _ => true
  e := ()
  he := rfl
  par := fun _ => 0
  hpar := fun _ _ => rfl
  en := fun _ => 0
  hen := fun _ _ => rfl
  q := fun _ => 0
  ι := It
  cnt := inferInstance
  deg := fun _ => 0
  X := fun _ => ∅
  m0 := fun _ _ _ => 0
  m1 := fun _ _ _ => 0
  B := Empty
  finB := inferInstance
  ends := Empty.elim
  C := Empty.elim

section mer
variable {A B : Type} [Countable A] [Countable B]
local notation "𝐙" => Y0 (A ⊕ B)
def tV (x : A ⊕ B) : (𝐙).V := (x, fun _ => (), fun _ => ())
lemma tV_eq (v : (𝐙).V) : tV v.1 = v := Prod.ext rfl (Prod.ext (funext fun x => x.elim0) (funext fun x => x.elim0))
def kd (x : A ⊕ B) : Fin 2 := x.elim (fun _ => 0) fun _ => 1
def e0 : Fin 0 → Option (𝐙).Λ := fun x => x.elim0
/-- discrete data of a tagged word -/
def φT (c : Σ n : ℕ, Fin n → A ⊕ B) : QQ (𝐙) 2 := ⟨c.1, fun k => (tV (c.2 k), kd (c.2 k)), fun _ => e0⟩
def φA (c : Σ n : ℕ, Fin n → A) : (𝐙).Disc := ⟨c.1, fun k => tV (.inl (c.2 k)), e0⟩
def φB (c : Σ n : ℕ, Fin n → B) : (𝐙).Disc := ⟨c.1, fun k => tV (.inr (c.2 k)), e0⟩
lemma φT_inj : Function.Injective (φT (A := A) (B := B)) := by
  rintro ⟨n, l⟩ ⟨n', l'⟩ h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  congr 1; funext k; exact congrArg (fun p : (𝐙).V × Fin 2 => p.1.1) (congrFun (congrArg Prod.fst this) k)
lemma φA_inj : Function.Injective (φA (A := A) (B := B)) := by
  rintro ⟨n, l⟩ ⟨n', l'⟩ h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  congr 1; funext k; exact Sum.inl.inj (congrArg (fun p : (𝐙).V => p.1) (congrFun (congrArg Prod.fst this) k))
lemma φB_inj : Function.Injective (φB (A := A) (B := B)) := by
  rintro ⟨n, l⟩ ⟨n', l'⟩ h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  congr 1; funext k; exact Sum.inr.inj (congrArg (fun p : (𝐙).V => p.1) (congrFun (congrArg Prod.fst this) k))
lemma rA (c : (𝐙).Disc) : c ∈ Set.range (φA (A := A) (B := B)) ↔ ∀ k, kd (c.2.1 k).1 = 0 := by
  constructor
  · rintro ⟨c, rfl⟩ k; rfl
  · intro h
    have : ∀ k, ∃ a, (c.2.1 k).1 = .inl a := fun k => by
      have := h k; revert this; cases (c.2.1 k).1 with
      | inl a => exact fun _ => ⟨a, rfl⟩
      | inr a => intro q; exact absurd q (by decide : ¬ (1 : Fin 2) = 0)
    choose l hl using this
    refine ⟨⟨c.1, l⟩, ?_⟩
    obtain ⟨n, v, η⟩ := c
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun k => ?_) (funext fun x => x.elim0)))
    show tV (.inl (l k)) = v k; rw [← hl k]; exact tV_eq _
lemma rB (c : (𝐙).Disc) : c ∈ Set.range (φB (A := A) (B := B)) ↔ ∀ k, kd (c.2.1 k).1 = 1 := by
  constructor
  · rintro ⟨c, rfl⟩ k; rfl
  · intro h
    have : ∀ k, ∃ a, (c.2.1 k).1 = .inr a := fun k => by
      have := h k; revert this; cases (c.2.1 k).1 with
      | inr a => exact fun _ => ⟨a, rfl⟩
      | inl a => intro q; exact absurd q (by decide : ¬ (0 : Fin 2) = 1)
    choose l hl using this
    refine ⟨⟨c.1, l⟩, ?_⟩
    obtain ⟨n, v, η⟩ := c
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun k => ?_) (funext fun x => x.elim0)))
    show tV (.inr (l k)) = v k; rw [← hl k]; exact tV_eq _
lemma rT (q : QQ (𝐙) 2) : q ∈ Set.range (φT (A := A) (B := B)) ↔ ∀ k, (q.2.1 k).2 = kd (q.2.1 k).1.1 := by
  constructor
  · rintro ⟨c, rfl⟩ k; rfl
  · intro h
    refine ⟨⟨q.1, fun k => (q.2.1 k).1.1⟩, ?_⟩
    obtain ⟨n, v, η⟩ := q
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun k => Prod.ext (tV_eq _) (h k).symm) (funext fun i => funext fun x => x.elim0)))

/-- **merging of words** -/
theorem merge (J : ℕ) : ∃ S : Wd (A ⊕ B) → Wd A × Wd B, MeasurePreserving S (WM (A ⊕ B) J) ((WM A J).prod (WM B J)) ∧
    ∀ w : Wd (A ⊕ B), w.2 ∈ Simp w.1.1 J → (S w).1.2 ∈ Simp (S w).1.1.1 J ∧ (S w).2.2 ∈ Simp (S w).2.1.1 J ∧
      (∀ t a, (t, Sum.inl a) ∈ lw w ↔ (t, a) ∈ lw (S w).1) ∧ ∀ t a, (t, Sum.inr a) ∈ lw w ↔ (t, a) ∈ lw (S w).2 := by
  let XT : QQ (𝐙) 2 → Type := fun q => Fin q.1 → ℝ
  let XD : (𝐙).Disc → Type := fun c => Fin c.1 → ℝ
  let ΦT : Wd (A ⊕ B) → OQ (𝐙) 2 := lft (X := XT) φT
  let ΦA : Wd A → (𝐙).Ω := lft (X := XD) (φA (A := A) (B := B))
  let ΦB : Wd B → (𝐙).Ω := lft (X := XD) (φB (A := A) (B := B))
  have mT : (WM (A ⊕ B) J).map ΦT = (rfQ (𝐙) 2 J).restrict {ω | ω.1 ∈ Set.range (φT (A := A) (B := B))} := lft_map (X := XT) φT (fun q => (volume : Measure (Fin q.1 → ℝ)).restrict (Simp q.1 J)) φT_inj
  have mA : (WM A J).map ΦA = ((𝐙).ref J).restrict {ω | ω.1 ∈ Set.range (φA (A := A) (B := B))} := lft_map (X := XD) φA (fun q => (volume : Measure (Fin q.1 → ℝ)).restrict (Simp q.1 J)) φA_inj
  have mB : (WM B J).map ΦB = ((𝐙).ref J).restrict {ω | ω.1 ∈ Set.range (φB (A := A) (B := B))} := lft_map (X := XD) φB (fun q => (volume : Measure (Fin q.1 → ℝ)).restrict (Simp q.1 J)) φB_inj
  obtain ⟨gA, gAm, gAe⟩ := back (X := XD) (φA (A := A) (B := B)) φA_inj ⟨⟨0, Fin.elim0⟩, Fin.elim0⟩
  obtain ⟨gB, gBm, gBe⟩ := back (X := XD) (φB (A := A) (B := B)) φB_inj ⟨⟨0, Fin.elim0⟩, Fin.elim0⟩
  have ΦTm : Measurable ΦT := lft_meas (X := XT) φT
  have ΦAm : Measurable ΦA := lft_meas (X := XD) φA
  have ΦBm : Measurable ΦB := lft_meas (X := XD) φB
  have pA : MeasurePreserving gA (((𝐙).ref J).restrict {ω | ω.1 ∈ Set.range (φA (A := A) (B := B))}) (WM A J) := ⟨gAm, by
    rw [← mA, Measure.map_map gAm ΦAm, show gA ∘ ΦA = id from funext gAe, Measure.map_id]⟩
  have pB : MeasurePreserving gB (((𝐙).ref J).restrict {ω | ω.1 ∈ Set.range (φB (A := A) (B := B))}) (WM B J) := ⟨gBm, by
    rw [← mB, Measure.map_map gBm ΦBm, show gB ∘ ΦB = id from funext gBe, Measure.map_id]⟩
  let TT : Fin 2 → Set (𝐙).Ω := ![{ω | ω.1 ∈ Set.range (φA (A := A) (B := B))}, {ω | ω.1 ∈ Set.range (φB (A := A) (B := B))}]
  have mSim : MeasurableSet {ω : OQ (𝐙) 2 | ω.2 ∈ Simp ω.1.1 J} := sg_set fun c => simp_meas _ _
  have mRT : MeasurableSet {ω : OQ (𝐙) 2 | ω.1 ∈ Set.range (φT (A := A) (B := B))} := sg_set fun c => MeasurableSet.const (c ∈ Set.range (φT (A := A) (B := B)))
  let G : Set (OQ (𝐙) 2) := {ω | ω.2 ∈ Simp ω.1.1 J} ∩ {ω | ω.1 ∈ Set.range (φT (A := A) (B := B))}
  have c2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  -- a tagged word has the right kinds in its two parts
  have kin : ∀ ω : OQ (𝐙) 2, ω.1 ∈ Set.range (φT (A := A) (B := B)) ↔ al ω ∈ Set.univ.pi TT := fun ω => by
    rw [rT]
    have a0 : ∀ i (j : Fin (lq ω.1 i).length), (ω.1.2.1 ((lq ω.1 i).get j)).2 = i := fun i j => (lq_mem ω.1 i _).1 (List.get_mem _ j)
    have t0 : al ω 0 ∈ TT 0 ↔ ∀ j : Fin (lq ω.1 0).length, kd (ω.1.2.1 ((lq ω.1 0).get j)).1.1 = 0 := rA _
    have t1 : al ω 1 ∈ TT 1 ↔ ∀ j : Fin (lq ω.1 1).length, kd (ω.1.2.1 ((lq ω.1 1).get j)).1.1 = 1 := rB _
    constructor
    · intro h i _
      rcases c2 i with rfl | rfl
      · exact t0.2 fun j => by rw [← h]; exact a0 0 j
      · exact t1.2 fun j => by rw [← h]; exact a0 1 j
    · intro h k
      have h0 := t0.1 (h 0 trivial); have h1 := t1.1 (h 1 trivial)
      rcases c2 (ω.1.2.1 k).2 with e | e
      · rw [e]; obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((lq_mem ω.1 0 k).2 e); rw [← hj]; exact (h0 j).symm
      · rw [e]; obtain ⟨j, hj⟩ := List.mem_iff_get.1 ((lq_mem ω.1 1 k).2 e); rw [← hj]; exact (h1 j).symm
  have simQ : ∀ᵐ ω ∂rfQ (𝐙) 2 J, ω.2 ∈ Simp ω.1.1 J := by
    unfold rfQ; rw [Measure.ae_sum_iff]; intro c
    rw [ae_map_iff (mk_m c).aemeasurable mSim]
    exact ae_restrict_mem (simp_meas _ _)
  have mAl : (((rfQ (𝐙) 2 J).restrict G).map al) = (Measure.pi fun _ : Fin 2 => (𝐙).ref J).restrict (Set.univ.pi TT) := by
    refine gen _ al_meas (mSim.inter mRT) (fun ω h => h.1) (al_key (J:ℝ)) (fun ω h ω' h' e => ?_) ?_
    · exact al_inj h.1 h'.1 e
    · have ss : ∀ᵐ ωs ∂(Measure.pi fun _ : Fin 2 => (𝐙).ref J), ∀ i, (ωs i).2 ∈ Simp (ωs i).1.1 J := by
        rw [ae_all_iff]; intro i
        exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (𝐙).ref J) i).ae (FH.PC.ref_simp (𝐙) J)
      filter_upwards [dist_ae (Y := 𝐙) (N := 2) J, ss] with ωs hd hs
      constructor
      · intro h
        obtain ⟨ω, h1, rfl⟩ := al_surj hs fun i j k l n => hd i j k l n
        exact ⟨ω, ⟨h1, (kin ω).2 h⟩, rfl⟩
      · rintro ⟨ω, h, rfl⟩; exact (kin ω).1 h.2
  let S : Wd (A ⊕ B) → Wd A × Wd B := fun w => (gA (al (ΦT w) 0), gB (al (ΦT w) 1))
  refine ⟨S, ?_, fun w hw => ?_⟩
  · have q1 : MeasurePreserving (fun w => al (ΦT w)) (WM (A ⊕ B) J) (Measure.pi fun i : Fin 2 => ((𝐙).ref J).restrict (TT i)) := by
      refine ⟨al_meas.comp ΦTm, ?_⟩
      rw [← Measure.restrict_pi_pi, ← mAl]
      have : (rfQ (𝐙) 2 J).restrict G = (WM (A ⊕ B) J).map ΦT := by
        rw [mT]; refine Measure.restrict_congr_set ?_
        filter_upwards [simQ] with ω h
        exact propext ⟨fun h => h.2, fun k => ⟨h, k⟩⟩
      rw [this, Measure.map_map al_meas ΦTm]; rfl
    have q2 := measurePreserving_piFinTwo fun i : Fin 2 => ((𝐙).ref J).restrict (TT i)
    exact (pA.prod pB).comp (q2.comp q1)
  · have hR : al (ΦT w) ∈ Set.univ.pi TT := (kin (ΦT w)).1 ⟨w.1, rfl⟩
    obtain ⟨c0, h0⟩ : (al (ΦT w) 0).1 ∈ Set.range (φA (A := A) (B := B)) := hR 0 trivial
    obtain ⟨c1, h1⟩ : (al (ΦT w) 1).1 ∈ Set.range (φB (A := A) (B := B)) := hR 1 trivial
    have ex0 : ∃ x : Wd A, ΦA x = al (ΦT w) 0 := by
      generalize al (ΦT w) 0 = o at h0; obtain ⟨c, v⟩ := o; dsimp only at h0; subst h0; exact ⟨⟨c0, v⟩, rfl⟩
    have ex1 : ∃ x : Wd B, ΦB x = al (ΦT w) 1 := by
      generalize al (ΦT w) 1 = o at h1; obtain ⟨c, v⟩ := o; dsimp only at h1; subst h1; exact ⟨⟨c1, v⟩, rfl⟩
    obtain ⟨x0, e0'⟩ := ex0
    obtain ⟨x1, e1'⟩ := ex1
    have s0 : (S w).1 = x0 := by show gA (al (ΦT w) 0) = x0; rw [← e0']; exact gAe x0
    have s1 : (S w).2 = x1 := by show gB (al (ΦT w) 1) = x1; rw [← e1']; exact gBe x1
    have sim : ∀ i, (al (ΦT w) i).2 ∈ Simp (al (ΦT w) i).1.1 J := fun i => by
      have mo : StrictMono fun j => (lq (ΦT w).1 i).get j := fun a b h => by
        have : (lq (ΦT w).1 i).Pairwise (· < ·) := (List.pairwise_lt_finRange _).sublist List.filter_sublist
        exact List.pairwise_iff_get.1 this a b h
      exact ⟨fun j => hw.1 _, fun j k h => hw.2 (mo h)⟩
    have mw : ∀ (t : ℝ) (y : A ⊕ B), (t, y) ∈ lw w ↔ (t, tV y) ∈ cf (al (ΦT w) (kd y)) := fun t y => by
      rw [cf_al, mem_fi]
      unfold lw Tq
      rw [List.mem_ofFn, List.mem_ofFn]
      refine exists_congr fun k => ?_
      show (w.2 k, w.1.2 k) = (t, y) ↔ ((w.2 k, tV (w.1.2 k)), kd (w.1.2 k)) = ((t, tV y), kd y)
      constructor
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; obtain ⟨h3, h4⟩ := Prod.mk.inj h1
        rw [h3]; exact congrArg _ (congrArg (fun p : (𝐙).V => p.1) h4)
    refine ⟨?_, ?_, fun t a => ?_, fun t a => ?_⟩
    · rw [s0]; have := sim 0; rw [← e0'] at this; exact this
    · rw [s1]; have := sim 1; rw [← e1'] at this; exact this
    · rw [mw, s0]; show _ ∈ cf (al (ΦT w) 0) ↔ _; rw [← e0', mem_cf]; unfold lw; rw [List.mem_ofFn]
      refine exists_congr fun k => ?_
      show (t, tV (.inl a)) = (x0.2 k, tV (.inl (x0.1.2 k))) ↔ (x0.2 k, x0.1.2 k) = (t, a)
      constructor
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, Sum.inl.inj (congrArg (fun p : (𝐙).V => p.1) h2)]
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
    · rw [mw, s1]; show _ ∈ cf (al (ΦT w) 1) ↔ _; rw [← e1', mem_cf]; unfold lw; rw [List.mem_ofFn]
      refine exists_congr fun k => ?_
      show (t, tV (.inr a)) = (x1.2 k, tV (.inr (x1.1.2 k))) ↔ (x1.2 k, x1.1.2 k) = (t, a)
      constructor
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, Sum.inr.inj (congrArg (fun p : (𝐙).V => p.1) h2)]
      · intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
end mer
end FH.W16
#print axioms FH.W16.merge
