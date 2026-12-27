/-
FH.W16_CW. **`ConfInt` and `ConfWord`** from `W14.Reduce.Data` and `NoPin` (`conf_word`). No axioms, no `sorry`.
-/
import FH.W16_Inv
import FH.W18_Words
import FH.PD_Red
open MeasureTheory FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
local notation "𝐘" => Ysy b ε hor d
instance WM_sf (A : Type) [Countable A] (β : ℝ) : SFinite (WM A β) := by unfold WM; infer_instance
/-- configuration with given failed labels at time 0 -/
def cg (η : Sl d → Option (𝐘).Λ) (v : Wd (𝐘).V) : (𝐘).Ω := ⟨⟨v.1.1, v.1.2, η⟩, v.2⟩
theorem cg_emb (η : Sl d → Option (𝐘).Λ) : MeasurableEmbedding (cg b ε hor d η) := by
  let π : (𝐘).Ω → Wd (𝐘).V := fun ω => ⟨⟨ω.1.1, ω.1.2.1⟩, ω.2⟩
  have mπ : Measurable π := sg_meas fun c => mk_m (X := fun c : (Σ n : ℕ, Fin n → (𝐘).V) => Fin c.1 → ℝ) ⟨c.1, c.2.1⟩
  refine ⟨fun v w h => congrArg π h, sg_meas fun c => mk_m (X := fun c : (𝐘).Disc => Fin c.1 → ℝ) ⟨c.1, c.2, η⟩, fun s hs => ?_⟩
  have e : cg b ε hor d η '' s = {ω | ω.1.2.2 = η} ∩ π ⁻¹' s := by
    ext ω; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨rfl, hv⟩
    · rintro ⟨h, hs⟩; exact ⟨π ω, hs, by rw [← h]; rfl⟩
  rw [e]; exact (sg_set fun c => MeasurableSet.const (c.2.2 = η)).inter (mπ hs)
theorem ref_sum : (𝐘).ref J = ∑ η : Sl d → Option (𝐘).Λ, (WM (𝐘).V J).map (cg b ε hor d η) := by
  ext s hs
  rw [FH.PC.ref_ap (𝐘) J s hs, Measure.finset_sum_apply, ENNReal.tsum_sigma']
  have e1 : ∀ n : ℕ, (∑' q : (Fin n → (𝐘).V) × (Sl d → Option (𝐘).Λ), (volume.restrict (Simp n (J:ℝ))) (Sigma.mk (β := fun c : (𝐘).Disc => Fin c.1 → ℝ) ⟨n, q⟩ ⁻¹' s)) =
      ∑ η : Sl d → Option (𝐘).Λ, ∑' l : Fin n → (𝐘).V, (volume.restrict (Simp n (J:ℝ))) (Sigma.mk (β := fun c : (𝐘).Disc => Fin c.1 → ℝ) ⟨n, l, η⟩ ⁻¹' s) := fun n => by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
  refine (tsum_congr e1).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [(cg_emb b ε hor d η).map_apply]
  unfold WM; rw [Measure.sum_apply _ ((cg_emb b ε hor d η).measurable hs), ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_congr fun l => ((mk_emb (⟨n, l⟩ : Σ n : ℕ, Fin n → (𝐘).V)).map_apply (volume.restrict (Simp n (J:ℝ))) (cg b ε hor d η ⁻¹' s)).symm
/-- term of the path expansion on a pair of words -/
def RT (α : Sl d → b.Λ) (s : Slot (Coord T (Pl d) E)) (p : Wd (EvT d) × Wd (𝐘).V) : ℂ :=
  if Valid true (cfg' b ε hor d p.2 α) then swF b ε P hor d J (turn 1) (cfg' b ε hor d p.2 α) *
      ((gw b ε P hor d J 0 (cfg' b ε hor d p.2 α) α p.1 : ℂ) * (wholeH d ρ u (mkH (lp b α) (exL b ε hor (Mw b ε hor d (cfg' b ε hor d p.2 α) p.1))) * W18.pcJ b ε hor d τ u (cfg' b ε hor d p.2 α)) s) else 0
variable {b ε P hor d J ρ τ u}
theorem RT_int (hD : D.Good) (hτ : P.τ = D.τ) (hn : NoPin b ε hor d τ) (ht : TermInt b ε P hor d J ρ τ u) (α s) :
    Integrable (RT b ε P hor d J ρ τ u α s) ((WM (EvT d) J).prod (WM (𝐘).V J)) ∧
      ∫ p, RT b ε P hor d J ρ τ u α s p ∂(WM (EvT d) J).prod (WM (𝐘).V J) = ∫ w, WT b ε P hor d J ρ τ u α w s ∂WM (Itm b ε hor d) J := by
  obtain ⟨hu, h2⟩ := unmerge (A := EvT d) (B := (𝐘).V) J
  have e : RT b ε P hor d J ρ τ u α s =ᵐ[(WM (EvT d) J).prod (WM (𝐘).V J)] fun p => WT b ε P hor d J ρ τ u α (um p) s := h2.mono fun p hp =>
    (WT_pt b ε P hor d J ρ τ u hD hτ hn (um_simp hp) hp.2.1 (um_mem p).1 (um_mem p).2 ⟨hp.1, hp.2.2⟩ α s).symm
  have i := ht α s
  have m : AEStronglyMeasurable (fun w => WT b ε P hor d J ρ τ u α w s) (((WM (EvT d) J).prod (WM (𝐘).V J)).map um) := by rw [hu.map_eq]; exact i.1
  refine ⟨((hu.integrable_comp i.1).2 i).congr e.symm, ?_⟩
  rw [integral_congr_ae e, ← hu.map_eq, integral_map hu.measurable.aemeasurable m]
/-- one valid configuration -/
theorem conf_one (hD : D.Good) (hτ : P.τ = D.τ) {σ : ℝ → (𝐘).V → E → ℂ} {B : ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hp : Interface.Probes b ε hor d J (Readout.sample u hu) ρ σ B)
    {v : Wd (𝐘).V} (hv : v.2 ∈ Simp v.1.1 J) (η : Sl d → Option (𝐘).Λ) (s) :
    (if Valid true (cg b ε hor d η v) then confJ b ε P hor d J ρ τ u (cg b ε hor d η v) s else 0) =
      ∑ α : Sl d → b.Λ, if mk (Y := 𝐘) α = η then ∫ e, RT b ε P hor d J ρ τ u α s (e, v) ∂WM (EvT d) J else 0 := by
  set θ := cg b ε hor d η v with hθ
  have hv' : θ.2 ∈ Simp θ.1.1 J := hv
  have cf' : ∀ α : Sl d → b.Λ, mk (Y := 𝐘) α = η → cfg' b ε hor d v α = θ := fun α h => by rw [hθ, ← h]; rfl
  by_cases vd : Valid true θ
  swap
  · rw [if_neg vd]; symm
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · unfold RT; simp only [cf' α h, if_neg vd, integral_zero]
    · rfl
  rw [if_pos vd, W18.one_conf hu hp P.hτ.le θ s]
  let F : HB d J → ℂ := fun γ => (Interface.wholeJ d J (Readout.sample u hu) ρ γ * W18.pcJ b ε hor d τ u θ) s
  have iF : ∀ s, Integrable (fun γ => (W18.pcJ b ε hor d τ u θ * Interface.wholeJ d J (Readout.sample u hu) ρ γ) s) (muB P J 0 (mkB b ε hor d J (θ, false))) :=
    W18.int_mul _ (W18.whole_int hp P.hτ.le _)
  have iF' : Integrable F (muB P J 0 (mkB b ε hor d J (θ, false))) := (iF s).congr (Filter.Eventually.of_forall fun γ => congrFun (mul_comm (W18.pcJ b ε hor d τ u θ) (Interface.wholeJ d J (Readout.sample u hu) ρ γ)) s)
  have mF : Measurable F := by
    have h : Measurable fun γ => (Interface.wholeJ d J (Readout.sample u hu) ρ γ * W18.pcJ b ε hor d τ u θ) s := by
      simp only [Jet.prod_cf]
      refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun c _ => ?_
      split_ifs
      · exact (FH.W13.Phys.whole_meas hp a).mul_const _
      · exact measurable_const
    exact h
  let f : Hs d → ℂ := Function.extend Subtype.val F fun _ => 0
  have ff : ∀ γ : HB d J, f γ.1 = F γ := fun γ => Subtype.val_injective.extend_apply _ _ γ
  have mf : Measurable f := val_emb.measurable_extend mF measurable_const
  have L := his_lab b ε P hor d J hD hτ le_rfl vd hv' mf (by simpa only [ff] using iF')
  have e1 : (∫ γ : HB d J, (if veto b ε hor d J γ.1 θ then 1 else 0) * F γ ∂muB P J 0 (mkB b ε hor d J (θ, false))) = ∫ ω : HB d J, (if veto b ε hor d J ω.1 θ then f ω.1 else 0) ∂muB P J 0 (mkB b ε hor d J (θ, false)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun γ => by dsimp only; rw [ff]; split_ifs <;> simp)
  show swF b ε P hor d J (turn 1) θ * (∫ γ : HB d J, (if veto b ε hor d J γ.1 θ then 1 else 0) * F γ ∂muB P J 0 (mkB b ε hor d J (θ, false))) = _
  rw [e1, L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : mk (Y := 𝐘) α = η
  swap
  · rw [if_neg h, if_neg (show ¬ mk (Y := 𝐘) α = θ.1.2.2 from h), mul_zero]
  rw [if_pos h, if_pos (show mk (Y := 𝐘) α = θ.1.2.2 from h), ← integral_const_mul]
  refine integral_congr_ae ((ae_gd b ε hor d J θ).mono fun e he => ?_)
  unfold RT; dsimp only
  rw [cf' α h, if_pos vd]
  have c : Can J (mkH (lp b α) (exL b ε hor (Mw b ε hor d θ e))) := L_can b ε hor d J e.1.2 hv' he.1 he.2 _
  rw [show f (mkH (lp b α) (exL b ε hor (Mw b ε hor d θ e))) = F ⟨_, c⟩ from ff ⟨_, c⟩]; rfl
theorem conf_word' (hD : D.Good) (hτ : P.τ = D.τ) (hn : NoPin b ε hor d τ) (ht : TermInt b ε P hor d J ρ τ u) {B : ℝ} (ho : ∀ s a, ∑ e, ‖ρ s a e‖ ≤ B) (hm : ∀ a e, Measurable fun s => ρ s a e) :
    ConfWord b ε P hor d J ρ τ u := by
  intro hu
  have hp : Interface.Probes b ε hor d J (Readout.sample u hu) ρ (fun _ _ _ => 0) (max (max B 1) (Fintype.card T)) :=
    FH.W13.Phys.sample_probes (r := FH.C86Q.noRead J) ⟨le_max_right _ _, fun _ _ a _ _ => by simp, fun _ _ _ t => t.elim, fun s a => (ho s a).trans (le_max_left _ _), hm,
      fun s v => by simp only [norm_zero, Finset.sum_const_zero]; positivity, fun _ _ => measurable_const⟩ u hu
  have mV : MeasurableSet {ω : (𝐘).Ω | Valid true ω} := FH.PD.val_meas b ε hor d
  have R := fun α s => RT_int (u := u) (ρ := ρ) hD hτ hn ht α s
  let G : Slot (Coord T (Pl d) E) → (𝐘).Ω → ℂ := fun s => {ω : (𝐘).Ω | Valid true ω}.indicator fun ω => confJ b ε P hor d J ρ τ u ω s
  have ae1 : ∀ s η, (fun v => G s (cg b ε hor d η v)) =ᵐ[WM (𝐘).V J] fun v => ∑ α : Sl d → b.Λ, if mk (Y := 𝐘) α = η then ∫ e, RT b ε P hor d J ρ τ u α s (e, v) ∂WM (EvT d) J else 0 := fun s η =>
    (WM_simp (𝐘).V J).mono fun v hv => (Set.indicator_apply _ _ _).trans (conf_one hD hτ hu hp hv η s)
  have i1 : ∀ s η (α : Sl d → b.Λ), Integrable (fun v => if mk (Y := 𝐘) α = η then ∫ e, RT b ε P hor d J ρ τ u α s (e, v) ∂WM (EvT d) J else 0) (WM (𝐘).V J) := fun s η α => by
    split_ifs
    · exact (R α s).1.integral_prod_right
    · exact integrable_zero _ _ _
  have i2 : ∀ s η, Integrable (fun v => G s (cg b ε hor d η v)) (WM (𝐘).V J) := fun s η => (integrable_finset_sum _ fun α _ => i1 s η α).congr (ae1 s η).symm
  have i3 : ∀ s η, Integrable (G s) ((WM (𝐘).V J).map (cg b ε hor d η)) := fun s η => (cg_emb b ε hor d η).integrable_map_iff.2 (i2 s η)
  have i4 : ∀ s, Integrable (G s) ((𝐘).ref J) := fun s => by rw [ref_sum]; exact integrable_finset_sum_measure.2 fun η _ => i3 s η
  refine ⟨fun s => (integrable_indicator_iff mV).1 (i4 s), ?_⟩
  funext s
  show ∫ ω in {ω | Valid true ω}, confJ b ε P hor d J ρ τ u ω s ∂(𝐘).ref J = _
  rw [← integral_indicator mV]
  show ∫ ω, G s ω ∂(𝐘).ref J = _
  rw [ref_sum, integral_finset_sum_measure fun η _ => i3 s η]
  have e1 : ∀ η, ∫ ω, G s ω ∂(WM (𝐘).V J).map (cg b ε hor d η) = ∑ α : Sl d → b.Λ, if mk (Y := 𝐘) α = η then ∫ w, WT b ε P hor d J ρ τ u α w s ∂WM (Itm b ε hor d) J else 0 := fun η => by
    rw [(cg_emb b ε hor d η).integral_map, integral_congr_ae (ae1 s η), integral_finset_sum _ fun α _ => i1 s η α]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [← (R α s).2, integral_prod_symm _ (R α s).1]
    · exact integral_zero _ _
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ α : Sl d → b.Λ, (∑ η, if mk (Y := 𝐘) α = η then ∫ w, WT b ε P hor d J ρ τ u α w s ∂WM (Itm b ε hor d) J else 0) = ∫ w, WT b ε P hor d J ρ τ u α w s ∂WM (Itm b ε hor d) J := fun α => by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp only [e2]
  rw [← integral_finset_sum _ fun α _ => ht α s, int_WM (J:ℝ) (integrable_finset_sum _ fun α _ => ht α s)]
  refine tsum_congr fun n => tsum_congr fun l => integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show (∑ α, ∑ γ : Fin (n+1) → (Sl d → b.Λ), _) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases k : γ 0 = γ (Fin.last n)
  · rw [if_pos k, Finset.sum_eq_single (γ 0) (fun α _ h => if_neg fun q => h q.1.symm) (fun h => absurd (Finset.mem_univ _) h)]
    exact if_pos ⟨rfl, k.symm⟩
  · rw [if_neg k]; exact Finset.sum_eq_zero fun α _ => if_neg fun q => k (q.1.trans q.2.symm)
/-- **`ConfWord` holds** under `Data` and `NoPin` -/
theorem conf_word {μ B : ℝ} {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} (h : FH.W14.Reduce.Data b ε μ P hor d ρ τ O B) (hn : NoPin b ε hor d τ) :
    ConfWord b ε P hor d J ρ τ u := conf_word' h.good h.tau hn (W18.term_int b ε P hor d J ρ τ u h) h.ord h.ordm
end FH.W16
#print axioms FH.W16.conf_word
