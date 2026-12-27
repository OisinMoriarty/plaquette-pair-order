/-
FH.PC_A10: **Lemma A.10(1) for the starting family of `pmB`: `FH.PB.A10S`** (`A10S_of`). The density of `π_Z` cancels the factors `Γ_Z`, tilt and `|w|_jet` of `f_Z`; footprints with `Γ_Z = 0` contribute nothing; the bit `χ_Z` and the markers that are not units do not enter the path measure (`muB_congr`).
Nothing is assumed about the dependence of the path integral on the marked configurations (no measurability of `𝒲` is used). No axioms, no `sorry`.
-/
import FH.PC_A25
import FH.PA_Vac
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC
/-! ## measures -/
section meas
variable {Ω : Type*} [MeasurableSpace Ω]
lemma lint_pi : ∀ {n : ℕ} (ν : Fin n → Measure Ω) [∀ i, SigmaFinite (ν i)] (ρ : Fin n → Ω → ℝ≥0∞), (∀ i, Measurable (ρ i)) → ∫⁻ x, ∏ i, ρ i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ x, ρ i x ∂ν i
  | 0, ν, _, ρ, h => by simp
  | n + 1, ν, _, ρ, h => by
    have e := (measurePreserving_piFinSuccAbove ν 0).symm
    have m : Measurable fun x : Fin (n+1) → Ω => ∏ i, ρ i (x i) := Finset.measurable_prod _ fun i _ => (h i).comp (measurable_pi_apply i)
    rw [← e.lintegral_comp m]
    have p : ∀ q : Ω × (Fin n → Ω), ∏ i, ρ i ((MeasurableEquiv.piFinSuccAbove (fun _ => Ω) 0).symm q i) = ρ 0 q.1 * ∏ i : Fin n, ρ i.succ (q.2 i) := fun q => by
      rw [Fin.prod_univ_succ]; rfl
    simp only [p]
    rw [lintegral_prod_mul (f := ρ 0) (g := fun y : Fin n → Ω => ∏ i, ρ i.succ (y i)) (h 0).aemeasurable (Finset.measurable_prod _ fun i _ => (h i.succ).comp (measurable_pi_apply i)).aemeasurable, Fin.prod_univ_succ]
    congr 1; exact lint_pi (fun i => ν i.succ) (fun i => ρ i.succ) fun i => h i.succ
lemma pi_wd {n : ℕ} (ν : Fin n → Measure Ω) [∀ i, SigmaFinite (ν i)] (ρ : Fin n → Ω → ℝ≥0∞) (h : ∀ i, Measurable (ρ i)) [∀ i, SigmaFinite ((ν i).withDensity (ρ i))] :
    Measure.pi (fun i => (ν i).withDensity (ρ i)) = (Measure.pi ν).withDensity fun x => ∏ i, ρ i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi, lint_pi _ _ h]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm
/-- a coordinate that the integrand does not read, without any measurability -/
lemma pi_fst {n : ℕ} {B : Type*} [MeasurableSpace B] (μ : Fin n → Measure Ω) [∀ i, SigmaFinite (μ i)] (κ : Measure B) [IsProbabilityMeasure κ] (F : (Fin n → Ω) → ℂ) :
    ∫ θ, F (fun i => (θ i).1) ∂Measure.pi (fun i => (μ i).prod κ) = ∫ x, F x ∂Measure.pi μ := by
  have e := (measurePreserving_arrowProdEquivProdArrow Ω B (Fin n) μ fun _ => κ)
  have := e.integral_comp (MeasurableEquiv.measurableEmbedding _) fun z : (Fin n → Ω) × (Fin n → B) => F z.1
  rw [integral_fun_fst] at this
  simpa using this
end meas
/-! ## the reference measure -/
section ref
variable {S : Type} [Fintype S] [LinearOrder S] (Y : Sys S)
lemma mk_me (c : Y.Disc) : Measurable (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c) := fun _ hs => (MeasurableSpace.measurableSet_iInf.1 hs c : _)
lemma fib_meas (c : Y.Disc) : MeasurableSet {ω : Y.Ω | ω.1 = c} := (disc_meas (Y := Y) (γ := Prop) (fun a => a = c) (measurableSet_singleton True) : _) |> fun h => by
  have : {ω : Y.Ω | ω.1 = c} = (fun ω : Y.Ω => (ω.1 = c)) ⁻¹' {True} := by ext ω; simp
  rw [this]; exact h
lemma ref_ap (β : ℝ) (s : Set Y.Ω) (hs : MeasurableSet s) : Y.ref β s = ∑' c, (volume.restrict (Simp c.1 β)) (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c ⁻¹' s) := by
  unfold Sys.ref; rw [Measure.sum_apply _ hs]; exact tsum_congr fun c => Measure.map_apply (mk_me Y c) hs
instance ref_sf (β : ℝ) : SigmaFinite (Y.ref β) := by
  refine Measure.sigmaFinite_of_countable (S := Set.range fun c : Y.Disc => {ω : Y.Ω | ω.1 = c}) (Set.countable_range _) ?_ ?_
  · rintro _ ⟨c, rfl⟩
    rw [ref_ap Y β _ (fib_meas Y c), tsum_eq_single c]
    · have : Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c ⁻¹' {ω : Y.Ω | ω.1 = c} = Set.univ := by ext u; simp
      rw [this, Measure.restrict_apply_univ]
      rcases le_or_gt 0 β with h | h
      · exact (vol_Simp _ _ h).trans_lt ENNReal.ofReal_lt_top
      · refine (measure_mono fun u hu => ?_).trans_lt (Metric.isBounded_closedBall (x := (0 : Fin c.1 → ℝ)) (r := 1)).measure_lt_top
        rcases isEmpty_or_nonempty (Fin c.1) with e | ⟨⟨i⟩⟩
        · rw [Subsingleton.elim u 0]; simp
        · have := hu.1 i; linarith
    · intro c' hc'
      have : Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c' ⁻¹' {ω : Y.Ω | ω.1 = c} = ∅ := by ext u; simpa using hc'
      rw [this, measure_empty]
  · ext ω; simp
lemma ref_simp (β : ℝ) : ∀ᵐ ω ∂(Y.ref β), ω.2 ∈ Simp ω.1.1 β := by
  unfold Sys.ref; rw [Measure.ae_sum_iff]; intro c
  have e : MeasurableEmbedding (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c) := FH.PA.emb_mk c
  rw [e.ae_map_iff]
  exact ae_restrict_mem (simp_meas _ _)
variable {Y}
lemma foot_meas' (τ : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) : MeasurableSet {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z} := by
  classical
  have key : ∀ c : S × Fin M, Measurable fun ω : Y.Ω => (c ∈ foot τ M ω) := fun c => by
    refine meas_sigma fun a => ?_
    have h1 : Measurable fun u : Fin a.1 → ℝ => ∃ k, c.1 ∈ Y.X (a.2.1 k).1 ∧ u k ∈ slabS τ c.2 := by
      refine Measurable.exists fun k => ?_
      exact measurable_const.and (measurableSet_setOf.1 ((measurable_pi_apply k) measurableSet_Ico))
    have h2 : Measurable fun u : Fin a.1 → ℝ => 0 < volume (Fset τ (⟨a, u⟩ : Y.Ω) c.1 c.2) := by
      have m : MeasurableSet {p : (Fin a.1 → ℝ) × ℝ | p.2 ∈ slabS τ c.2 ∧ stk a.2.1 a.2.2 (Nt p.1 p.2) c.1 ≠ none} :=
        (measurable_snd measurableSet_Ico).inter (((measurable_from_top (f := fun k : ℕ => stk a.2.1 a.2.2 k c.1 ≠ none)).comp (Nt_meas2 a.1)).setOf)
      exact measurableSet_setOf.1 (measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := volume) m))
    have e : (fun u : Fin a.1 → ℝ => c ∈ foot τ M (⟨a, u⟩ : Y.Ω)) = fun u => (∃ k, c.1 ∈ Y.X (a.2.1 k).1 ∧ u k ∈ slabS τ c.2) ∨ 0 < volume (Fset τ (⟨a, u⟩ : Y.Ω) c.1 c.2) := by
      funext u; simp only [foot, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e]; exact h1.or h2
  have v : Measurable fun ω : Y.Ω => Valid true ω := by
    have : (fun ω : Y.Ω => Valid true ω) = fun ω : Y.Ω => (fun a : Y.Disc => Valid true (⟨a, 0⟩ : Y.Ω)) ω.1 := by
      funext ω; exact propext ⟨fun h => ⟨h.off, h.inp, h.fail, h.seam⟩, fun h => ⟨h.off, h.inp, h.fail, h.seam⟩⟩
    rw [this]; exact disc_meas (Y := Y) fun a : Y.Disc => Valid true (⟨a, 0⟩ : Y.Ω)
  have f : {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z} = {ω | Valid true ω} ∩ ⋂ c, {ω | c ∈ foot τ M ω ↔ c ∈ Z} := by
    ext ω; simp [Finset.ext_iff]
  rw [f]
  exact (measurableSet_setOf.2 v).inter (MeasurableSet.iInter fun c => measurableSet_setOf.2 ((key c).iff measurable_const))
lemma foot_meas (M : ℕ) (Z : Finset (S × Fin M)) : MeasurableSet {ω : Y.Ω | Valid true ω ∧ foot 1 M ω = Z} := foot_meas' 1 M Z
end ref
/-! ## the path measure reads the units only -/
section mu
variable {d J : ℕ} [NeZero d] [NeZero J]
lemma act_inj {z z' : MkB d J} {a} (h : z.act = some a) (h' : z'.act = some a) : z = z' := by
  cases z <;> cases z' <;> simp only [MkB.act, reduceCtorEq] at h h'
  rename_i x u a1 a2 s x' u' a1' a2' s'
  have := h.trans h'.symm
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, List.cons.injEq, and_true] at this
  obtain ⟨h1, ⟨rfl, rfl, rfl⟩, rfl, -⟩ := this
  rw [Subtype.ext h1]
lemma skt_perm {l l' : List (ℝ × Ac d)} (h : l.Perm l') : skt l = skt l' := by
  classical
  let r : ℝ × Ac d → ℝ × Ac d → Prop := fun a b => key a ≤ key b
  haveI : IsAntisymm _ r := ⟨fun a b h1 h2 => by
    have : (a.1, Encodable.encode a.2) = (b.1, Encodable.encode b.2) := toLex.injective (le_antisymm h1 h2 : key a = key b)
    exact Prod.ext (by simpa using congrArg Prod.fst this) (Encodable.encode_injective (by simpa using congrArg Prod.snd this))⟩
  have so : ∀ l : List (ℝ × Ac d), (skt l).Sorted r := fun l => by
    have := List.sorted_mergeSort (le := fun a b : ℝ × Ac d => decide (key a ≤ key b)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2) (fun a b => by simpa using le_total (key a) (key b)) l
    unfold List.Sorted; refine List.Pairwise.imp (fun h => ?_) this; simpa [r] using h
  exact List.eq_of_perm_of_sorted ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)) (so l) (so l')
lemma unB_perm {G G' : Finset (MkB d J)} (h : ∀ z : MkB d J, z.act ≠ none → (z ∈ G ↔ z ∈ G')) : (unB G).Perm (unB G') := by
  have nd : ∀ G : Finset (MkB d J), (unB G).Nodup := fun G => G.nodup_toList.filterMap fun a a' b h1 h2 => act_inj h1 h2
  refine (List.perm_ext_iff_of_nodup (nd G) (nd G')).2 fun a => ?_
  unfold unB; simp only [List.mem_filterMap, Finset.mem_toList]
  exact exists_congr fun z => and_congr_left fun hz => h z (by rw [hz]; simp)
lemma muB_congr (P : Params) (g : ℝ) {G G' : Finset (MkB d J)} (h : ∀ z : MkB d J, z.act ≠ none → (z ∈ G ↔ z ∈ G')) : muB P J g G = muB P J g G' := by
  unfold muB
  have : ∀ l : List (ℝ × Ac d), skt (l ++ unB G) = skt (l ++ unB G') := fun l => skt_perm ((unB_perm h).append_left l)
  simp only [this]
end mu
section main
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- a unit of the mark list belongs to a vertex -/
lemma mem_un (θ : (𝐘).Ω × Bool) (x : Pl d) (u) (a a' : Letter) (s : ℤ) : (MkB.un x u a a' s : MkB d J) ∈ mkB b ε hor d J θ ↔
    ∃ k, ∃ h : 0 < θ.1.2 k ∧ θ.1.2 k < J, x ∈ (𝐘).X (θ.1.1.2.1 k).1 ∧ (MkB.un x u a a' s : MkB d J) = .un x ⟨θ.1.2 k, h⟩ (b.prox ((θ.1.1.2.1 k).2.1 x)) (b.prox ((θ.1.1.2.1 k).2.2 x)) (θ.1.1.2.1 k).1.src := by
  classical
  unfold mkB; dsimp only
  rw [Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨k, -, h⟩ := Finset.mem_biUnion.1 h
      split_ifs at h with hk
      · obtain ⟨x', hx', h⟩ := Finset.mem_biUnion.1 h
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, reduceCtorEq, or_false, and_false, exists_false] at h
        have hh : (MkB.un x u a a' s : MkB d J) = .un x' ⟨θ.1.2 k, hk⟩ (b.prox ((θ.1.1.2.1 k).2.1 x')) (b.prox ((θ.1.1.2.1 k).2.2 x')) (θ.1.1.2.1 k).1.src := by
          rcases h with h | h
          · exact h
          · split_ifs at h
            · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false] at h
            · simp at h
        have e : x = x' := by injection hh
        subst e; exact ⟨k, hk, hx', hh⟩
      · simp at h
    · obtain ⟨c, -, h⟩ := Finset.mem_biUnion.1 h
      have im : ∀ (p : Prop) [Decidable p] (A : Finset (MkB d J)) (z : MkB d J), z ∈ (if p then ∅ else A) → z ∈ A := fun p _ A z h => by
        split_ifs at h
        · simp at h
        · exact h
      have h := im _ _ _ h
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion, reduceCtorEq, or_false, and_false, exists_false] at h
  · rintro ⟨k, h, hx, e⟩
    refine Or.inl (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ?_⟩)
    rw [dif_pos h]; refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
    rw [e]; simp only [Finset.mem_union, Finset.mem_insert, true_or]
lemma un_cell {Z : Finset (Sl d × Fin J)} {ω : (𝐘).Ω} {χ : Bool} (hf : foot 1 J ω ⊆ Z) {z : MkB d J} (hz : z ∈ mkB b ε hor d J (ω, χ)) (ha : z.act ≠ none) : z.cell ∈ SZr d J Z := by
  classical
  cases z with
  | ps x j => exact absurd rfl ha
  | ed c nm hd => exact absurd rfl ha
  | un x u a a' s =>
    obtain ⟨k, h, hx, e⟩ := (mem_un b ε hor d J (ω, χ) x u a a' s).1 hz
    have hu : u = ⟨ω.2 k, h⟩ := by injection e
    subst hu
    have hj : ⌊ω.2 k⌋ < J := Int.floor_lt.2 (by exact_mod_cast h.2)
    have h0 : 0 ≤ ⌊ω.2 k⌋ := Int.floor_nonneg.2 h.1.le
    let j : Fin J := ⟨⌊ω.2 k⌋.toNat, by omega⟩
    have jv : ((j : ℕ) : ℝ) = (⌊ω.2 k⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    have jt : FH.PA.tj J ⌊ω.2 k⌋ = j := Fin.ext (by show (⌊ω.2 k⌋ % J).toNat = _; rw [Int.emod_eq_of_lt h0 hj])
    have mz : ((x, j) : Sl d × Fin J) ∈ Z := hf (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨k, hx, by
      unfold slabS; rw [jv, mul_one, mul_one]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩⟩)
    show cellR (x, ω.2 k) ∈ _
    unfold cellR SZr; split_ifs with hfr
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩
      have : nxt (d := d) (J := J) (x, FH.PA.tj J (⌊ω.2 k⌋ - 1)) 2 = (x, j) := by
        refine Prod.ext rfl ?_
        show FH.PA.tj J ((((⌊ω.2 k⌋ - 1) % J).toNat : ℕ) + 1) = j
        rw [← jt]; refine Fin.ext ?_
        show (((((⌊ω.2 k⌋ - 1) % J).toNat : ℕ) + 1 : ℤ) % J).toNat = (⌊ω.2 k⌋ % J).toNat
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_emod, sub_add_cancel]
      show nxt (d := d) (J := J) (x, FH.PA.tj J (⌊ω.2 k⌋ - 1)) 2 ∈ Z
      rw [this]; exact mz
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show (x, FH.PA.tj J ⌊ω.2 k⌋) ∈ Z
      rw [jt]; exact mz
/-- density of `π_Z` against the reference measure on the configurations with footprint `Z` -/
def rhoZ (κ : ℝ) (Z : Finset (Sl d × Fin J)) (ω : (𝐘).Ω) : ℝ≥0∞ := ENNReal.ofReal (jet (P.τ * P.μ) (J * 1) ω) * ((GZ b ε P hor d J κ Z)⁻¹ * ENNReal.ofReal (AR.tilt κ 18 1 (gtF D ε) J Z ω))
abbrev refZ (Z : Finset (Sl d × Fin J)) : Measure (𝐘).Ω := ((𝐘).ref (J * 1)).restrict {ω | Valid true ω ∧ foot 1 J ω = Z}
lemma jm : Measurable fun ω : (𝐘).Ω => ENNReal.ofReal (jet (P.τ * P.μ) (J * 1) ω) := (jet_meas _ (by positivity)).ennreal_ofReal
lemma rho_meas (κ : ℝ) (Z) : Measurable (rhoZ b ε P hor d J κ Z) := (jm b ε P hor d J).mul (((tilt_meas zero_le_one).ennreal_ofReal).const_mul _)
lemma piZ_eq (κ : ℝ) (Z) : piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J Z = (refZ b ε hor d J Z).withDensity (rhoZ b ε P hor d J κ Z) := by
  unfold piZ nu rhoZ
  exact (withDensity_mul _ (jm b ε P hor d J) (((tilt_meas zero_le_one).ennreal_ofReal).const_mul _)).symm
lemma sw0 (hτ : 0 < D.τ) (y : C.Fld) (ω : (𝐘).Ω) (h : jet (P.τ * P.μ) (J * 1) ω = 0) : swF b ε P hor d J y ω = 0 := by
  unfold jet at h
  have h := (mul_eq_zero.1 h).resolve_right (Real.exp_pos _).ne'
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h
  unfold swF; rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_mul]
  have a0 : ‖(𝐘).m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ = 0 := by linarith [norm_nonneg ((𝐘).m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1), norm_nonneg ((𝐘).m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1)]
  have a1 : ‖(𝐘).m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ = 0 := by linarith [norm_nonneg ((𝐘).m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1), norm_nonneg ((𝐘).m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1)]
  have a0 := norm_eq_zero.1 a0; have a1 := norm_eq_zero.1 a1
  have key : ((D.τ * Real.exp (ysF * (ω.1.2.1 k).1.deg) : ℝ) : ℂ) * sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 = 0 := by
    by_cases c : (ω.1.2.1 k).1.skew = true
    · have : (𝐘).m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 = _ := if_pos c
      rw [← this]; exact a1
    · have : (𝐘).m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 = _ := if_neg c
      rw [← this]; exact a0
  have ne : ((D.τ * Real.exp (ysF * (ω.1.2.1 k).1.deg) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : D.τ * Real.exp (ysF * (ω.1.2.1 k).1.deg) ≠ 0)
  rw [(mul_eq_zero.1 key).resolve_left ne]; ring
open Classical in
/-- the density cancels -/
lemma cancel (hτ : 0 < D.τ) {κ : ℝ} {Z : Finset (Sl d × Fin J)} (h0 : GZ b ε P hor d J κ Z ≠ 0) (h1 : GZ b ε P hor d J κ Z ≠ ⊤) (ω₀ : Hs d) (ω : (𝐘).Ω) (y : C.Fld) :
    ((rhoZ b ε P hor d J κ Z ω).toReal : ℂ) * f0 b ε P hor d J κ Z ω₀ ω y = swF b ε P hor d J y ω * if veto b ε hor d J ω₀ ω then 1 else 0 := by
  have g0 : (GZ b ε P hor d J κ Z).toReal ≠ 0 := (ENNReal.toReal_pos h0 h1).ne'
  have t0 : AR.tilt κ 18 1 (gtF D ε) J Z ω ≠ 0 := (AR.tilt_pos ω).ne'
  have r : (rhoZ b ε P hor d J κ Z ω).toReal = jet (P.τ * P.μ) (J * 1) ω * ((GZ b ε P hor d J κ Z).toReal⁻¹ * AR.tilt κ 18 1 (gtF D ε) J Z ω) := by
    unfold rhoZ; rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (jet_nonneg _ _ _), ENNReal.toReal_ofReal (AR.tilt_pos ω).le]
  rw [r]; unfold f0
  by_cases j0 : jet (P.τ * P.μ) (J * 1) ω = 0
  · rw [sw0 b ε P hor d J hτ y ω j0, j0]; simp
  · have a : ((GZ b ε P hor d J κ Z).toReal : ℂ) ≠ 0 := by exact_mod_cast g0
    have c : (AR.tilt κ 18 1 (gtF D ε) J Z ω : ℂ) ≠ 0 := by exact_mod_cast t0
    have e : (jet (P.τ * P.μ) (J * 1) ω : ℂ) ≠ 0 := by exact_mod_cast j0
    push_cast
    generalize (jet (P.τ * P.μ) (J * 1) ω : ℂ) = j at *; generalize (AR.tilt κ 18 1 (gtF D ε) J Z ω : ℂ) = t at *; generalize ((GZ b ε P hor d J κ Z).toReal : ℂ) = G at *
    field_simp
open Classical in
/-- the path integral of the coefficients, on marks without bit -/
def Fint (κ g : ℝ) (y : C.Fld) {n : ℕ} (Z : Fin n → Finset (Sl d × Fin J)) (ω : Fin n → (𝐘).Ω) : ℂ :=
  ∫ ω₀, (pmB d P hor J).w y ω₀ * ∏ i, (if cfg b ε hor d J (Z i) (ω i) then f0 b ε P hor d J κ (Z i) ω₀.1 (ω i) y else 0) ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => mkB b ε hor d J (ω i, false))
lemma half_prob : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := ⟨by rw [Measure.smul_apply, Measure.count_univ]; simp [ENNReal.inv_mul_cancel]⟩
open Classical in
/-- one term of (C5) for the starting family -/
theorem term_eq (hτ : 0 < D.τ) (κ g : ℝ) (y : C.Fld) {n : ℕ} (Z : Fin n → (F0B b ε P hor d J κ g).ι) :
    (∫ θ, ∫ ω, let G := Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1
        (pmB d P hor J).w y ω * Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) * ∏ i, ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y
        ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) ∂Measure.pi fun i => ((F0B b ε P hor d J κ g).lab (Z i)).π) =
    ∫ ω, (∏ i, swF b ε P hor d J y (ω i)) * W20 b ε P hor d J g y ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 := by
  haveI := half_prob
  haveI pr : ∀ i, IsProbabilityMeasure (piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1) := fun i => ⟨piZ_prob (Z i).2.2.2.1 (Z i).2.2.2.2⟩
  -- (1) the integrand reads the configurations only
  have s1 : ∀ θ : ∀ i, ((F0B b ε P hor d J κ g).lab (Z i)).Θ, (∫ ω, let G := Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1
        (pmB d P hor J).w y ω * Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) * ∏ i, ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y
        ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1)) = Fint b ε P hor d J κ g y (fun i => (Z i).1) fun i => (θ i).1.1 := fun θ => by
    have e0 : ∀ ω G, Complex.exp ((Pot.zero (pmB d P hor J)).tot y ω G) = 1 := fun ω G => by
      have : (Pot.zero (pmB d P hor J)).tot y ω G = 0 := tsum_empty (β := Empty)
      rw [this, Complex.exp_zero]
    have e1 : ∀ ω G i, ((F0B b ε P hor d J κ g).lab (Z i)).f ω G (θ i).1 (θ i).2 y = if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω.1 (θ i).1.1 y else 0 := fun _ _ _ => rfl
    dsimp only
    simp only [e0, e1, mul_one]
    unfold Fint
    by_cases c : ∀ i, cfg b ε hor d J (Z i).1 (θ i).1.1
    · have : (pmB d P hor J).mu g (Finset.univ.biUnion fun i => ((F0B b ε P hor d J κ g).lab (Z i)).marks (θ i).1) = (pmB d P hor J).mu g (Finset.univ.biUnion fun i => mkB b ε hor d J ((θ i).1.1, false)) := by
        refine muB_congr P g fun z hz => ?_
        rw [Finset.mem_biUnion, Finset.mem_biUnion]
        refine exists_congr fun i => and_congr_right fun _ => ?_
        show z ∈ (mkB b ε hor d J (orient (θ i).1)).filter (fun z => z.cell ∈ SZr d J (Z i).1) ↔ _
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨h, -⟩
          cases z with
          | ps x j => exact absurd rfl hz
          | ed c nm hd => exact absurd rfl hz
          | un x u a a' s => exact (mem_un b ε hor d J ((θ i).1.1, false) x u a a' s).2 ((mem_un b ε hor d J (orient (θ i).1) x u a a' s).1 h)
        · intro h
          refine ⟨?_, un_cell b ε hor d J (c i).2.2 h hz⟩
          cases z with
          | ps x j => exact absurd rfl hz
          | ed c nm hd => exact absurd rfl hz
          | un x u a a' s => exact (mem_un b ε hor d J (orient (θ i).1) x u a a' s).2 ((mem_un b ε hor d J ((θ i).1.1, false) x u a a' s).1 h)
      rw [this]
    · push_neg at c; obtain ⟨i, hi⟩ := c
      have z : ∀ ω₀ : HB d J, ∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω₀.1 (θ i).1.1 y else 0) = 0 := fun ω₀ => Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      have z1 : ∀ m : Measure (HB d J), ∫ ω₀, (pmB d P hor J).w y ω₀ * ∏ i, (if cfg b ε hor d J (Z i).1 (θ i).1.1 then f0 b ε P hor d J κ (Z i).1 ω₀.1 (θ i).1.1 y else 0) ∂m = 0 := fun m => by simp only [z, mul_zero, integral_zero]
      exact (z1 _).trans (z1 _).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall s1)]
  -- (2) forget the empty lists and the bit
  let e : ∀ i, ((F0B b ε P hor d J κ g).lab (Z i)).Θ ≃ᵐ (𝐘).Ω × Bool := fun i =>
    { toFun := fun x => x.1, invFun := fun x => (x, fun e => e.elim), left_inv := fun x => Prod.ext rfl (funext fun e => e.elim), right_inv := fun x => rfl
      measurable_toFun := measurable_fst, measurable_invFun := measurable_id.prodMk (measurable_pi_lambda _ fun e => e.elim) }
  have me : ∀ i, MeasurePreserving (e i) ((F0B b ε P hor d J κ g).lab (Z i)).π ((piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)) := fun i => by
    haveI : IsEmpty ((F0B b ε P hor d J κ g).lab (Z i)).nF := inferInstanceAs (IsEmpty Empty)
    haveI : IsProbabilityMeasure (Measure.pi fun j => (pmB d P hor J).trLaw (((F0B b ε P hor d J κ g).lab (Z i)).x j) (((F0B b ε P hor d J κ g).lab (Z i)).r j) ((pmB d P hor J).nT g (((F0B b ε P hor d J κ g).lab (Z i)).r j))) := by
      rw [Measure.pi_of_empty]; infer_instance
    exact measurePreserving_fst
  haveI sf : ∀ i, SigmaFinite ((F0B b ε P hor d J κ g).lab (Z i)).π := fun i => by
    haveI : IsEmpty ((F0B b ε P hor d J κ g).lab (Z i)).nF := inferInstanceAs (IsEmpty Empty)
    haveI : IsProbabilityMeasure (Measure.pi fun j => (pmB d P hor J).trLaw (((F0B b ε P hor d J κ g).lab (Z i)).x j) (((F0B b ε P hor d J κ g).lab (Z i)).r j) ((pmB d P hor J).nT g (((F0B b ε P hor d J κ g).lab (Z i)).r j))) := by
      rw [Measure.pi_of_empty]; infer_instance
    show SigmaFinite (((piZ (𝐘) (P.τ * P.μ) κ 18 1 (gtF D ε) J (Z i).1).prod ((2 : ℝ≥0∞)⁻¹ • Measure.count)).prod _)
    infer_instance
  have mp := measurePreserving_pi _ _ me
  have s2 := mp.integral_comp (MeasurableEquiv.piCongrRight e).measurableEmbedding fun x : Fin n → (𝐘).Ω × Bool => Fint b ε P hor d J κ g y (fun i => (Z i).1) fun i => (x i).1
  refine s2.trans ?_
  rw [pi_fst]
  -- (3) the density
  haveI s3 : ∀ i, SigmaFinite ((refZ b ε hor d J (Z i).1).withDensity (rhoZ b ε P hor d J κ (Z i).1)) := fun i => by rw [← piZ_eq]; infer_instance
  simp only [piZ_eq]
  have hm : Measurable fun x : Fin n → (𝐘).Ω => ∏ i, rhoZ b ε P hor d J κ (Z i).1 (x i) := Finset.measurable_prod _ fun i _ => (rho_meas b ε P hor d J κ _).comp (measurable_pi_apply i)
  have hl : ∀ x : Fin n → (𝐘).Ω, ∏ i, rhoZ b ε P hor d J κ (Z i).1 (x i) < ⊤ := fun x => ENNReal.prod_lt_top fun i _ => by
    unfold rhoZ; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (Z i).2.2.2.1)) ENNReal.ofReal_lt_top)
  rw [pi_wd _ _ fun i => rho_meas b ε P hor d J κ _, integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall hl)]
  -- (4) almost every configuration is admissible
  have good : ∀ᵐ ω ∂Measure.pi (fun i => refZ b ε hor d J (Z i).1), ∀ i, cfg b ε hor d J (Z i).1 (ω i) := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂(refZ b ε hor d J (Z i).1), cfg b ε hor d J (Z i).1 x := by
      filter_upwards [ae_restrict_mem (μ := (𝐘).ref (J * 1)) (foot_meas (Y := 𝐘) J (Z i).1), ae_restrict_of_ae (ref_simp (𝐘) (J * 1))] with x h1 h2
      exact ⟨h1.1, by simpa using h2, h1.2.le⟩
    exact (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae h
  refine integral_congr_ae ?_
  filter_upwards [good] with ω hω
  rw [Complex.real_smul, ENNReal.toReal_prod, Complex.ofReal_prod]; unfold Fint W20
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => ?_)
  show (∏ i, ((rhoZ b ε P hor d J κ (Z i).1 (ω i)).toReal : ℂ)) * (_ * ∏ i, (if cfg b ε hor d J (Z i).1 (ω i) then f0 b ε P hor d J κ (Z i).1 ω₀.1 (ω i) y else 0)) = (∏ i, swF b ε P hor d J y (ω i)) * (_ * ∏ i, (if veto b ε hor d J ω₀.1 (ω i) then 1 else 0))
  rw [mul_left_comm, ← Finset.prod_mul_distrib, mul_left_comm (∏ i, swF b ε P hor d J y (ω i)), ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (hω i)]; exact cancel b ε P hor d J hτ (Z i).2.2.2.1 (Z i).2.2.2.2 ω₀.1 (ω i) y
/-- a footprint with `Γ_Z = 0` carries no signed weight -/
lemma sw_null (hτ : 0 < D.τ) (κ : ℝ) (Z : Finset (Sl d × Fin J)) (h : GZ b ε P hor d J κ Z = 0) (y : C.Fld) : ∀ᵐ ω ∂(refZ b ε hor d J Z), swF b ε P hor d J y ω = 0 := by
  have h' : ∫⁻ ω, ENNReal.ofReal (jet (P.τ * P.μ) (J * 1) ω) * ENNReal.ofReal (AR.tilt κ 18 1 (gtF D ε) J Z ω) ∂(refZ b ε hor d J Z) = 0 := by
    rw [← h]; unfold GZ GamZ nu
    rw [lintegral_withDensity_eq_lintegral_mul _ (jm b ε P hor d J) (tilt_meas zero_le_one).ennreal_ofReal]; rfl
  rw [lintegral_eq_zero_iff ((jm b ε P hor d J).mul (tilt_meas zero_le_one).ennreal_ofReal)] at h'
  filter_upwards [h'] with ω hω
  refine sw0 b ε P hor d J hτ y ω ?_
  have := (mul_eq_zero.1 hω).resolve_right (by rw [ENNReal.ofReal_eq_zero, not_le]; exact AR.tilt_pos ω)
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 this) (jet_nonneg _ _ _)
/-- **Lemma A.10(1): `FH.PB.A10S` holds**, for every `κ`, `g`, `ε` -/
theorem A10S_of (hτ : 0 < D.τ) (κ g : ℝ) : A10S b ε P hor d J κ g := by
  classical
  intro h25 y _
  unfold Zrep Mid
  refine tsum_congr fun n => congrArg _ ?_
  let ι := (F0B b ε P hor d J κ g).ι
  let f : ι → CZ d J := fun Z => ⟨Z.1, Z.2.2.1⟩
  let φ : (Fin n → ι) → Fin n → CZ d J := fun Z i => f (Z i)
  have hφ : Function.Injective φ := fun Z Z' h => funext fun i => Subtype.ext (congrArg (fun q : CZ d J => q.1) (congrFun h i))
  refine Eq.trans ?_ (hφ.tsum_eq (f := fun Z : Fin n → CZ d J => if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
    ∫ ω, (∏ i, swF b ε P hor d J (FH.W.cx y) (ω i)) * W20 b ε P hor d J g (FH.W.cx y) ω ∂Measure.pi fun i => refZ b ε hor d J (Z i).1 else 0) fun Z hZ => ?_)
  · refine tsum_congr fun Z => ?_
    have e : (Pairwise fun i j => Disjoint ((F0B b ε P hor d J κ g).lab (Z i)).S ((F0B b ε P hor d J κ g).lab (Z j)).S) ↔ Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1 :=
      forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => SZr_disj d J _ _
    by_cases c : Pairwise fun i j => Apart d J (φ Z i).1 (φ Z j).1
    · refine (if_pos (e.2 c)).trans (Eq.trans ?_ (if_pos c).symm); exact term_eq b ε P hor d J hτ κ g _ Z
    · exact (if_neg fun h => c (e.1 h)).trans (if_neg c).symm
  · by_contra hr
    apply hZ; dsimp only
    have : ∃ i, GZ b ε P hor d J κ (Z i).1 = 0 := by
      by_contra c; push_neg at c
      exact hr ⟨fun i => ⟨(Z i).1, (Z i).2.1, (Z i).2, c i, h25 _⟩, rfl⟩
    obtain ⟨i, hi⟩ := this
    split_ifs
    · refine integral_eq_zero_of_ae ?_
      have := (Measure.quasiMeasurePreserving_eval (μ := fun i => refZ b ε hor d J (Z i).1) i).ae (sw_null b ε P hor d J hτ κ _ hi (FH.W.cx y))
      filter_upwards [this] with ω hω
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hω, zero_mul]; rfl
    · rfl
end main
end FH.PC
#print axioms FH.PC.A10S_of
