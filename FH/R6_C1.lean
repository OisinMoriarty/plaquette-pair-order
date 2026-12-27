/-
FH.R6_C1: **Lemma C.1 (cutting), (C1), is a THEOREM for the path model `pmC`** (`cutC : FH.BR.CutR (pmC d J P hor) g`), for every cube, also with a face at the seam of the time circle.
`rhoC Q Go` = the exterior measure on records; it depends on the exterior marks only. `C1_lint`: `∫ H dμ_{Gi∪Go} = ∫ρ(de)∫ H dμ^Q_{Gi}(·|e)` for `H ≥ 0`; `C1_bind`: the same as measures. No axioms, no `sorry`.
-/
import FH.R6_Pw
import FH.R6_Fin
import FH.R5_Ana
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (skt_unique skt_pw hs_mk val_emb)
open FH.HX.Sh (Sx ms)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J] (P : Params) (g : ℝ)
/-- free events with their number -/
abbrev Ls (d : ℕ) [NeZero d] := Σ n : ℕ, (Fin n → EvT d)
/-- **the exterior measure `ρ`** -/
def rhoC (Q : Box) (Go : Finset (MkB d J)) : Measure (ExB d J) :=
  (Measure.sum fun c : KT d × Ls d × (KT d × KT d) => ((volume : Measure (Fin c.2.1.1 → ℝ)).restrict (Sx 0 J c.2.1.1)).map (Er Go c.2.2 c.1 c.2.1.2)).withDensity (Xd P g Q J)
instance (Q : Box) (Go : Finset (MkB d J)) : SFinite (rhoC P g Q Go) := by unfold rhoC; infer_instance
/-! ## measurability -/
lemma lf_Lm {n : ℕ} (ev : Fin n → EvT d) : Lm (lf ev : (Fin n → ℝ) → List (ℝ × Ac d)) := Lm.of (τ := fun i (t : Fin n → ℝ) => t i) (fun i => measurable_pi_apply i) _
lemma Er_meas (Go : Finset (MkB d J)) (w : KT d × KT d) (β : KT d) {n : ℕ} (ev : Fin n → EvT d) : Measurable (Er Go w β ev) :=
  measurable_const.prodMk (measurable_const.prodMk ((Lm.skt (Lm.app (lf_Lm ev) (Lm.const _)) β).prodMk measurable_const))
lemma Xd_meas (Q : Box) : Measurable (Xd P g Q J : ExB d J → ℝ≥0∞) := by
  classical
  exact Measurable.ite (Aok_meas Q) ((Dou_meas P g Q).comp (star_meas Q)) measurable_const
lemma gl_meas (Q : Box) (Gi : Finset (MkB d J)) (γ : KT d) {n : ℕ} (ev : Fin n → EvT d) : Measurable fun p : ExB d J × (Fin n → ℝ) => gl Q Gi p.1 γ ev p.2 := by
  classical
  have h : Measurable fun p : Hs d × (Fin n → ℝ) => mkH (fun x => if seam Q J x then γ x else p.1.1.2.1 x) (skt (acs p.1 ++ lf ev p.2 ++ unB Gi)) := by
    refine hs_prod fun b => ?_
    exact Lm.skt (α := fun x => if seam Q J x then γ x else b.2.1 x) (L := fun p : (Fin b.1 → ℝ) × (Fin n → ℝ) => acs (⟨b, p.1⟩ : Hs d) ++ lf ev p.2 ++ unB Gi)
      (Lm.app (Lm.app (Lm.of (τ := fun i (p : (Fin b.1 → ℝ) × (Fin n → ℝ)) => p.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst) b.2.2) (Lm.of (τ := fun i (p : (Fin b.1 → ℝ) × (Fin n → ℝ)) => p.2 i) (fun i => (measurable_pi_apply i).comp measurable_snd) _)) (Lm.const _))
  exact h.comp ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
lemma inA_ms (Q : Box) (a : Ac d) : MeasurableSet {t : ℝ | inA Q J (t, a)} := mand (inT_meas (J := J) Q) (MeasurableSet.const (∀ u ∈ uo a, inS Q u.1))
lemma inA_mi (Q : Box) {n : ℕ} (i : Fin n) (a : Ac d) : MeasurableSet {t : Fin n → ℝ | inA Q J (t i, a)} := by
  have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
  exact mi (inA_ms Q a)
theorem Rr_meas (Q : Box) (Gi Go : Finset (MkB d J)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) (β γ : KT d) {k l : ℕ} (e1 : Fin k → EvT d) (e2 : Fin l → EvT d) (w : KT d × KT d) :
    Measurable fun p : (Fin l → ℝ) × (Fin k → ℝ) => Rr P g Q Gi Go H β γ e1 e2 p.2 p.1 w := by
  classical
  have mE := (Er_meas Go w β e2).comp (measurable_fst : Measurable fun p : (Fin l → ℝ) × (Fin k → ℝ) => p.1)
  refine ((Xd_meas P g Q).comp mE).mul (Measurable.ite (mE (Rok_meas Q)) (Measurable.ite ?_ ?_ measurable_const) measurable_const)
  · exact mand (MeasurableSet.const _) (mall fun i => measurable_snd (inA_mi Q i _))
  · exact (Kf_meas P g Q hH).comp (mE.prodMk ((gl_meas Q Gi γ e1).comp (mE.prodMk measurable_snd)))
/-! ## sums -/
lemma tsum4 {V W Γ U : Type*} (f : V → W → Γ → U → ℝ≥0∞) : ∑' v, ∑' w, ∑' c, ∑' u, f v w c u = ∑' c, ∑' u, ∑' v, ∑' w, f v w c u := by
  calc _ = ∑' p : V × W, ∑' q : Γ × U, f p.1 p.2 q.1 q.2 := by
        rw [ENNReal.tsum_prod']; exact tsum_congr fun v => tsum_congr fun w => (ENNReal.tsum_prod' (f := fun q : Γ × U => f v w q.1 q.2)).symm
    _ = ∑' q : Γ × U, ∑' p : V × W, f p.1 p.2 q.1 q.2 := ENNReal.tsum_comm
    _ = _ := by rw [ENNReal.tsum_prod']; exact tsum_congr fun c => tsum_congr fun u => ENNReal.tsum_prod' (f := fun p : V × W => f p.1 p.2 c u)
open Classical in
/-- a word is a word on the seam sites and a word on the others -/
lemma wj_sum (Q : Box) (f : KT d → ℝ≥0∞) : ∑' β : KT d, ∑' γ : KT d, (if (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e) then f (wj Q J β γ) else 0) = ∑' α, f α := by
  let B : KT d → KT d := fun α x => if seam Q J x then .e else α x
  let C : KT d → KT d := fun α x => if seam Q J x then α x else .e
  have w : ∀ α, wj Q J (B α) (C α) = α := fun α => funext fun x => by unfold wj; by_cases q : seam Q J x <;> simp [B, C, q]
  have e : ∀ β γ : KT d, (if (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e) then f (wj Q J β γ) else 0) = ∑' α, if (B α, C α) = (β, γ) then f α else 0 := fun β γ => by
    by_cases h : (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e)
    · have b : B (wj Q J β γ) = β := funext fun x => by by_cases q : seam Q J x <;> simp [B, wj, q, h.1 x]
      have c : C (wj Q J β γ) = γ := funext fun x => by by_cases q : seam Q J x <;> simp [C, wj, q, h.2 x]
      rw [if_pos h, tsum_eq_single (wj Q J β γ) fun α hα => if_neg fun q => hα (by
        rw [← w α, (Prod.mk.inj q).1, (Prod.mk.inj q).2]), if_pos (by rw [b, c])]
    · rw [if_neg h]
      refine (ENNReal.tsum_eq_zero.2 fun α => if_neg fun q => h ?_).symm
      rw [← (Prod.mk.inj q).1, ← (Prod.mk.inj q).2]
      exact ⟨fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  simp only [e]
  rw [← ENNReal.tsum_prod (f := fun β γ => ∑' α, if (B α, C α) = (β, γ) then f α else 0), ENNReal.tsum_comm]
  refine tsum_congr fun α => ?_
  rw [tsum_eq_single (B α, C α) fun p hp => if_neg fun q => hp q.symm]
  exact if_pos rfl
/-! ## the two sides -/
variable {P g}
/-- the kernel as a sum over raw labels -/
theorem ker_raw (Q : Box) (Gi Go : Finset (MkB d J)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) (w : KT d × KT d) (β : KT d) {l : ℕ} (e2 : Fin l → EvT d) (t : Fin l → ℝ) :
    Xd P g Q J (Er Go w β e2 t) * ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q Gi (Er Go w β e2 t) = ∑' γ : KT d, ∑' u : Ls d, ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 e2 s t w := by
  classical
  have mR : ∀ (γ : KT d) (u : Ls d), Measurable fun s => Rr P g Q Gi Go H β γ u.2 e2 s t w := fun γ u => (Rr_meas P g Q Gi Go hH β γ u.2 e2 w).comp (measurable_const.prodMk measurable_id)
  set e := Er Go w β e2 t with he
  rw [ker_lint P g Q Gi e hH]
  by_cases hR : Rok Q e
  swap
  · rw [if_neg hR, mul_zero]
    refine (ENNReal.tsum_eq_zero.2 fun γ => ENNReal.tsum_eq_zero.2 fun u => ?_).symm
    have : ∀ s, Rr P g Q Gi Go H β γ u.2 e2 s t w = 0 := fun s => by unfold Rr; rw [if_neg hR, mul_zero]
    simp only [this, lintegral_zero]
  rw [if_pos hR]
  let F : (Σ n : ℕ, KT d × (Fin n → EvT d)) → ℝ≥0∞ := fun c => ∫⁻ s in Ti Q J c.1, Kf P g Q H e (gl Q Gi e c.2.1 c.2.2 s)
  let S : Set (Σ n : ℕ, KT d × (Fin n → EvT d)) := {c | (∀ x, ¬ seam Q J x → c.2.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (c.2.2 i) : Ac d), inS Q u.1}
  have e1 : ∑' c : Lin Q J d, ∫⁻ s in Ti Q J c.1.1, Kf P g Q H e (glu Q Gi e c s) = ∑' c, S.indicator F c := tsum_subtype S F
  rw [e1, ← ENNReal.tsum_mul_left, ENNReal.tsum_sigma']
  have e2' : ∀ n, ∑' c : KT d × (Fin n → EvT d), Xd P g Q J e * S.indicator F ⟨n, c⟩ = ∑' γ : KT d, ∑' ev : Fin n → EvT d, ∫⁻ s in Sx 0 J n, Rr P g Q Gi Go H β γ ev e2 s t w := fun n => by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun γ => tsum_congr fun ev => ?_
    by_cases hS : (⟨n, γ, ev⟩ : Σ n : ℕ, KT d × (Fin n → EvT d)) ∈ S
    · rw [Set.indicator_of_mem hS]
      show Xd P g Q J e * ∫⁻ s in Ti Q J n, Kf P g Q H e (gl Q Gi e γ ev s) = _
      have mK : Measurable fun s => Kf P g Q H e (gl Q Gi e γ ev s) := (Kf_meas P g Q hH).comp (measurable_const.prodMk ((gl_meas Q Gi γ ev).comp (measurable_const.prodMk measurable_id)))
      have mT : MeasurableSet {s : Fin n → ℝ | ∀ i, inT Q J (s i)} := mall fun i => by
        have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
        exact mi (inT_meas (J := J) Q)
      have sT : Ti Q J n = {s : Fin n → ℝ | ∀ i, inT Q J (s i)} ∩ Sx 0 J n := by
        ext s; exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩
      rw [sT, ← Measure.restrict_restrict mT, ← lintegral_indicator mT, ← lintegral_const_mul _ (mK.indicator mT)]
      refine lintegral_congr fun s => ?_
      unfold Rr; rw [if_pos hR]
      by_cases q : ∀ i, inT Q J (s i)
      · rw [Set.indicator_of_mem (show s ∈ {s : Fin n → ℝ | ∀ i, inT Q J (s i)} from q)]
        have hLc : Lc Q J γ ev s := ⟨hS.1, fun i => ⟨q i, hS.2 i⟩⟩
        rw [if_pos hLc]
      · rw [Set.indicator_of_notMem (show s ∉ {s : Fin n → ℝ | ∀ i, inT Q J (s i)} from q)]
        have hLc : ¬ Lc Q J γ ev s := fun h => q fun i => (h.2 i).1
        rw [if_neg hLc]
    · rw [Set.indicator_of_notMem hS, mul_zero]
      have : ∀ s ∈ Sx 0 J n, Rr P g Q Gi Go H β γ ev e2 s t w = (0 : (Fin n → ℝ) → ℝ≥0∞) s := fun s hs => by
        unfold Rr
        rw [if_neg (?_ : ¬ Lc Q J γ ev s), ite_self, mul_zero]; · rfl
        exact fun h => hS ⟨h.1, fun i => (h.2 i).2⟩
      rw [setLIntegral_congr_fun (HX.Sh.Sx_meas 0 J n) this]; simp
  rw [tsum_congr e2', ENNReal.tsum_comm]
  exact tsum_congr fun γ => (ENNReal.tsum_sigma' (fun u : Ls d => ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 e2 s t w)).symm
/-- the left side: `μ_G` split into interior and exterior free events -/
theorem mu_split (Q : Box) (G : Finset (MkB d J)) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂muB P J g G = ∑' α : KT d, ∑' u : Ls d, ∑' v : Ls d, ∫⁻ s in Sx 0 J u.1, ∫⁻ t in Sx 0 J v.1,
      (open Classical in if (∀ i, inA Q J (s i, (Sum.inl (u.2 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (t i, (Sum.inl (v.2 i) : Ac d)) then Wd P g J H (mkH α (skt (lf u.2 s ++ lf v.2 t ++ unB G))) else 0) := by
  classical
  have mW : Measurable (Wd P g J H : Hs d → ℝ≥0∞) := by
    have md : Measurable (dens P g J : Hs d → ℝ≥0∞) := ENNReal.measurable_ofReal.comp ((FH.PD.nm_meas fun c => ∏ i, am P g (c.2.2 i)).mul (Real.measurable_exp.comp (FH.PD.ocR_meas.const_mul _)))
    exact Measurable.ite (mand can_meas FH.PD.cls_meas) (md.mul hH) measurable_const
  rw [FH.PD.muB_lint P g G hH, tsum_fintype]
  refine Finset.sum_congr rfl fun α _ => ?_
  let lft : ℝ × EvT d → ℝ × Ac d := fun p => (p.1, Sum.inl p.2)
  let Ψ : Multiset (ℝ × EvT d) → ℝ≥0∞ := fun m => Wd P g J H (mkH α (skt (m.toList.map lft ++ unB G)))
  have pe : ∀ {m : Multiset (ℝ × EvT d)} {l : List (ℝ × Ac d)}, (m.map lft : Multiset _) = ↑l → Ψ m = Wd P g J H (mkH α (skt (l ++ unB G))) := fun {m l} h => by
    show Wd P g J H (mkH α (skt (m.toList.map lft ++ unB G))) = _
    rw [skt_unique (l' := skt (l ++ unB G)) ?_ (skt_pw _)]
    refine (List.Perm.append_right _ ?_).trans (skt_pm _).symm
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.coe_toList]; exact h
  have ml : ∀ {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → EvT d), (ms ts ev).map lft = ↑(lf ev ts) := fun ts ev => by
    unfold ms lf; rw [Multiset.map_map, List.ofFn_eq_map]; rfl
  have mΨ : ∀ (n : ℕ) (ev : Fin n → EvT d), Measurable fun ts : Fin n → ℝ => Ψ (ms ts ev) := fun n ev => by
    refine mcg (mW.comp (Lm.skt (Lm.app (lf_Lm ev) (Lm.const (unB G))) α)) fun ts => (pe (ml ts ev)).symm
  have S := shuffleA Ψ mΨ 0 J (fun p => inA Q J (p.1, (Sum.inl p.2 : Ac d))) fun e => inA_ms Q (Sum.inl e)
  have L : ∀ n, ∑ ev : Fin n → EvT d, ∫⁻ t in AR.Simp n J, (if Can J (FH.PD.hc (unB G) α ev t) ∧ cls J (FH.PD.hc (unB G) α ev t) then er ((∏ i, am P g ((FH.PD.hc (unB G) α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (FH.PD.hc (unB G) α ev t) fun _ _ => True)) * H (FH.PD.hc (unB G) α ev t) else 0) =
      ∑' ev : Fin n → EvT d, ∫⁻ ts in Sx 0 J n, Ψ (ms ts ev) := fun n => by
    have sS : AR.Simp n J = Sx 0 J n := by ext s; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [tsum_fintype, sS]
    exact Finset.sum_congr rfl fun ev _ => lintegral_congr fun ts => (pe (ml ts ev)).symm
  rw [tsum_congr L, S, ENNReal.tsum_sigma']
  refine tsum_congr fun k => tsum_congr fun e1 => ?_
  have m2 : ∀ (v : Ls d) (s : Fin k → ℝ), Ψ (ms s e1 + ms (fun i => (0:ℝ)) v.2) = Ψ (ms s e1 + ms (fun i => (0:ℝ)) v.2) := fun _ _ => rfl
  have pt : ∀ (v : Ls d) (s : Fin k → ℝ) (t : Fin v.1 → ℝ), Ψ (ms s e1 + ms t v.2) = Wd P g J H (mkH α (skt (lf e1 s ++ lf v.2 t ++ unB G))) := fun v s t => pe (by rw [Multiset.map_add, ml, ml]; rfl)
  have mj : ∀ v : Ls d, Measurable fun p : (Fin k → ℝ) × (Fin v.1 → ℝ) => if (∀ i, inA Q J (p.1 i, (Sum.inl (e1 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (p.2 i, (Sum.inl (v.2 i) : Ac d)) then Wd P g J H (mkH α (skt (lf e1 p.1 ++ lf v.2 p.2 ++ unB G))) else 0 := fun v => by
    refine Measurable.ite (mand (mall fun i => measurable_fst (inA_mi Q i _)) (mall fun i => mnot (measurable_snd (inA_mi Q i _)))) (mW.comp ?_) measurable_const
    exact Lm.skt (Lm.app (Lm.app (Lm.of (τ := fun i (p : (Fin k → ℝ) × (Fin v.1 → ℝ)) => p.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst) _) (Lm.of (τ := fun i (p : (Fin k → ℝ) × (Fin v.1 → ℝ)) => p.2 i) (fun i => (measurable_pi_apply i).comp measurable_snd) _)) (Lm.const (unB G))) α
  rw [← lintegral_tsum fun v => ((mj v).lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases h : ∀ i, inA Q J (s i, (Sum.inl (e1 i) : Ac d))
  · rw [if_pos h, ENNReal.tsum_sigma']
    refine tsum_congr fun l => tsum_congr fun e2 => lintegral_congr fun t => ?_
    by_cases h' : ∀ i, ¬ inA Q J (t i, (Sum.inl (e2 i) : Ac d))
    · rw [if_pos h', if_pos ⟨h, h'⟩]; exact pt ⟨l, e2⟩ s t
    · rw [if_neg h', if_neg fun q => h' q.2]
  · rw [if_neg h]
    refine (ENNReal.tsum_eq_zero.2 fun v => ?_).symm
    have : ∀ t : Fin v.1 → ℝ, (if (∀ i, inA Q J (s i, (Sum.inl (e1 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (t i, (Sum.inl (v.2 i) : Ac d)) then Wd P g J H (mkH α (skt (lf e1 s ++ lf v.2 t ++ unB G))) else 0) = 0 := fun t => if_neg fun q => h q.1
    simp only [this, lintegral_zero]
/-- **(C1) for nonnegative functions** -/
theorem C1_lint (hg : 0 ≤ g) {Q : Box} (hl : Q.len < J) {Gi Go : Finset (MkB d J)} (hi : ∀ z ∈ Gi, 0 < dep Q z.cell) (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω : HB d J, H ω.1 ∂muB P J g (open Classical in Gi ∪ Go) = ∫⁻ e, ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q Gi e ∂rhoC P g Q Go := by
  classical
  have mk := kl_meas (J := J) P g Q Gi hH
  -- right side
  have R : ∫⁻ e, ∫⁻ ω : HB d J, H ω.1 ∂kerC P g Q Gi e ∂rhoC P g Q Go = ∑' β : KT d, ∑' γ : KT d, ∑' u : Ls d, ∑' v : Ls d, ∑' w : KT d × KT d, ∫⁻ t in Sx 0 J v.1, ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w := by
    unfold rhoC
    rw [lintegral_withDensity_eq_lintegral_mul _ (Xd_meas P g Q) mk, lintegral_sum_measure, ENNReal.tsum_prod']
    refine tsum_congr fun β => ?_
    rw [← tsum4 (fun (v : Ls d) (w : KT d × KT d) (γ : KT d) (u : Ls d) => ∫⁻ t in Sx 0 J v.1, ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w), ENNReal.tsum_prod']
    refine tsum_congr fun v => tsum_congr fun w => ?_
    refine (lintegral_map ((Xd_meas P g Q).mul mk) (Er_meas Go w β v.2)).trans ?_
    refine (lintegral_congr fun t => ker_raw Q Gi Go hH w β v.2 t).trans ?_
    have mR : ∀ (γ : KT d) (u : Ls d), Measurable fun t => ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w := fun γ u => (Rr_meas P g Q Gi Go hH β γ u.2 v.2 w).lintegral_prod_right'
    rw [lintegral_tsum fun γ => (Measurable.ennreal_tsum fun u => mR γ u).aemeasurable]
    exact tsum_congr fun γ => lintegral_tsum fun u => (mR γ u).aemeasurable
  rw [R, mu_split Q (Gi ∪ Go) hH, ← wj_sum (J := J) Q]
  refine tsum_congr fun β => tsum_congr fun γ => ?_
  have main : ∀ u v : Ls d, ∑' w : KT d × KT d, ∫⁻ t in Sx 0 J v.1, ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w = if (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e) then
      ∫⁻ s in Sx 0 J u.1, ∫⁻ t in Sx 0 J v.1, (if (∀ i, inA Q J (s i, (Sum.inl (u.2 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (t i, (Sum.inl (v.2 i) : Ac d)) then Wd P g J H (mkH (wj Q J β γ) (skt (lf u.2 s ++ lf v.2 t ++ unB (Gi ∪ Go)))) else 0) else 0 := fun u v => by
    have sw : ∀ w, ∫⁻ t in Sx 0 J v.1, ∫⁻ s in Sx 0 J u.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w = ∫⁻ s in Sx 0 J u.1, ∫⁻ t in Sx 0 J v.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w := fun w =>
      lintegral_lintegral_swap (f := fun t s => Rr P g Q Gi Go H β γ u.2 v.2 s t w) (Rr_meas P g Q Gi Go hH β γ u.2 v.2 w).aemeasurable
    have m1 : ∀ w, Measurable fun p : (Fin u.1 → ℝ) × (Fin v.1 → ℝ) => Rr P g Q Gi Go H β γ u.2 v.2 p.1 p.2 w := fun w => (Rr_meas P g Q Gi Go hH β γ u.2 v.2 w).comp measurable_swap
    rw [tsum_congr sw, ← lintegral_tsum fun w => (m1 w).lintegral_prod_right'.aemeasurable]
    have i1 : ∀ s : Fin u.1 → ℝ, ∑' w, ∫⁻ t in Sx 0 J v.1, Rr P g Q Gi Go H β γ u.2 v.2 s t w = ∫⁻ t in Sx 0 J v.1, ∑' w, Rr P g Q Gi Go H β γ u.2 v.2 s t w := fun s =>
      (lintegral_tsum fun w => ((m1 w).comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    simp only [i1, pw hg hl hi ho H β γ u.2 v.2]
    by_cases c : (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e)
    · rw [if_pos c]
      refine lintegral_congr fun s => lintegral_congr fun t => ?_
      exact if_congr ⟨fun q => q.2, fun q => ⟨c, q⟩⟩ rfl rfl
    · rw [if_neg c]
      simp only [c, false_and, if_false, lintegral_zero]
  simp only [main]
  by_cases c : (∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e)
  · simp only [if_pos c]
  · simp only [if_neg c, tsum_zero]
end FH.R6
#print axioms FH.R6.ker_raw
#print axioms FH.R6.mu_split
#print axioms FH.R6.C1_lint
