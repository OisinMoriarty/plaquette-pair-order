/-
I1_SAV2. `V84K.ItemAV` for n = 2 (block u{0,3} R A'), for the actual model:
the limit of the error, measurability of the kernels, and the item at the call
sites (`NeedAt .. (SAV 2)`); n = 3 by the exchange `RQ.sav3_of`.
-/
import FH.I1_Item2
import FH.W19_Prep
import FH.RQ_Swap

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need FH.J86M
open FH.K8 (avB_int Se Se_nn)
open FH.K9 (Vt ucell rawk ctime)
open FH.I7 (Ga Gc vt_bd vt_meas)
open _root_.RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ}

section meas
variable {ρ : ℝ → Ac d → FH.W17.Ev3 d → ℂ} {τ : ℝ → (Ysy b ε hor d).V → FH.W17.Ev3 d → ℂ} {a : Link d → FH.W17.Ev3 d}
theorem S2_meas {m : ℕ} (hs : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (s s' : Bool) {G : HB d J → Fin (m^2) → ℂ} {g : HB d J → Fin (m^2) → ℝ}
    (hG : ∀ k, AEStronglyMeasurable (fun γ => G γ k) (Interface.law b ε P hor d J c R₀ N))
    (hg : ∀ l, AEStronglyMeasurable (fun γ => g γ l) (Interface.law b ε P hor d J c R₀ N)) (α : Lab' b ε P hor d J c R₀ N) (e y) :
    AEStronglyMeasurable (fun γ => S2 b ε P hor c R₀ N ρ τ a m s s' (G γ) (g γ) α e y γ) (Interface.law b ε P hor d J c R₀ N) := by
  unfold S2
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hG k).mul (AEStronglyMeasurable.const_mul ?_ _)
  refine Finset.aestronglyMeasurable_fun_sum _ fun l _ => (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg l)).mul ?_
  exact hs _ (u4_mem J m s s' k l) α.1 _
end meas

theorem avB_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Bool → Bool → Ω → ℂ} (h : ∀ s s', AEStronglyMeasurable (g s s') μ) :
    AEStronglyMeasurable (fun ω => avB fun s s' => g s s' ω) μ := by
  unfold avB
  simp only [div_eq_mul_inv]
  exact (Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => h s s').mul_const _

variable (h₂ : 2 ≤ d) (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)

theorem gz_meas (hc : ∀ (e : Link d) (κ : ℕ) (t : ℝ), 0 ≤ t →
      AEStronglyMeasurable ((path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).A e κ t) (Interface.law b ε P hor d J c R₀ N))
    {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s' : Bool) (z : Fin 3)
    (α : Lab' b ε P hor d J c R₀ N) (y : HI.Site d) (κ : ℕ) (l : Fin (m^2)) :
    AEStronglyMeasurable (fun γ => gz J m s' κ z (cu h₂ F hF f α y γ κ) l) (Interface.law b ε P hor d J c R₀ N) := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  unfold gz
  split_ifs with hl
  · have e : ucell J m l = κ := (Finset.mem_filter.1 hl).2.1
    have h0 : 0 ≤ loc J m κ l := by have := (FH.K9.bin_cell hJ hm0 hd l).1; rw [e] at this; unfold loc; linarith
    have h1 : loc J m κ l ≤ loc J m κ (l+1) := loc_mono κ (Nat.le_succ _)
    exact Finset.aestronglyMeasurable_fun_sum _ fun e _ => ((hc e κ _ (h0.trans h1)).sub (hc e κ _ h0)).const_mul _
  · exact aestronglyMeasurable_const

set_option maxHeartbeats 1000000 in
/-- **`ItemAV` 2** at one point, from the regularity facts `W19.Prep`, the localized norm and (H12) -/
theorem itemAV2_of [Countable (Lab' b ε P hor d J c R₀ N)] (hD : D.Good)
    (he : EarlierT b ε P hor d J c R₀ A N) (W : FH.W19.Prep b ε P hor d J c R₀ N h₂)
    {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hB : ∀ (k : Fin J) (s : ℝ) (x : HI.Site d), 0 ≤ s → s ≤ 1 → AEStronglyMeasurable
      (fun γ : HB d J => (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.primitive) :
    ItemAV (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs (fun e => (0,e))
      (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) 2 := by
  intro g hg
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  haveI := W.prob
  have hmom : AllMom b ε P hor d J c R₀ N := fun r ρ τ h => W.mom r ρ τ h
  have hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N := fun F i e lo hi => W.loc F i e lo hi
  have hr := W.rel
  have cB : Fintype.card Bool ≤ 8 := by simp
  have hs (m : ℕ) := W.coef (T := Bool) cB m
  have hE (m : ℕ) : Ev b ε hor d J (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) :=
    W.cut (T := Empty) (by simp) m (fun e => e.elim) (fun e => e.elim)
  have hz (m : ℕ) (s s') (k l : Fin (m^2)) := W.zero (T := Bool) _ _ _ (W.cut (T := Bool) cB m _ (u4_mem J m s s' k l))
  have hI := fun m s s' e e' k l => W.int f o m s s' e e' k l 2
  let 𝓁 := Interface.law b ε P hor d J c R₀ N
  have Gam (m : ℕ) (e s l) : AEStronglyMeasurable (fun γ => Ga b ε P hor c R₀ N f o m γ e s l) 𝓁 :=
    (vt_meas hD h₂ hB _ _).sub aestronglyMeasurable_const
  have Gcm (m : ℕ) (e s l) : AEStronglyMeasurable (fun γ => Gc b ε P hor c R₀ N f o m γ e s l) 𝓁 :=
    (vt_meas hD h₂ hB _ _).sub aestronglyMeasurable_const
  have hTz : ∀ᵐ γ ∂𝓁, γ ∈ Tz d J := _root_.RQ.law_ae b ε P hor d J c R₀ N
  choose K K0 hK using fun e => vt_bd F h8 (f e)
  let Kt : ℝ := ∑ e, (K e + |o e|)
  have Kt0 : 0 ≤ Kt := Finset.sum_nonneg fun e _ => add_nonneg (K0 e) (abs_nonneg _)
  have row {γ : HB d J} (hγ : γ ∈ Tz d J) (e : Link d) (u : ℝ) : ‖Vt b ε P hor J c R₀ N (f e) u γ - o e‖ ≤ Kt := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add_right (hK e γ hγ u) _).trans
      (Finset.single_le_sum (f := fun e => K e + |o e|) (fun e _ => add_nonneg (K0 e) (abs_nonneg _)) (Finset.mem_univ e))
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = MM F hF f := ⟨_,rfl⟩
  have M0 : 0 ≤ M := hM ▸ MM_nn F hF f
  let Er : ℕ → HB d J → ℂ := fun m γ => avB fun s s' => ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ y : J86.Cell d J, EAs h₂ F hF f o m s s' α e y γ
  have ErM : ∀ᶠ m : ℕ in atTop, J ∣ m → AEStronglyMeasurable (Er m) 𝓁 := by
    filter_upwards [eventually_gt_atTop 0] with m hm0 hd
    refine avB_meas fun s s' => Finset.aestronglyMeasurable_fun_sum _ fun α _ => Finset.aestronglyMeasurable_fun_sum _ fun e _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun y _ => ?_
    have gm (z) := gz_meas h₂ F hF f W.curr hm0 hd s' z α y.1 y.2
    unfold EAs
    exact (S2_meas (hs m) s s' (fun k => (Gam m e s k).sub (Gcm m e s k)) (gm 0) α e y.1).add
      ((S2_meas (hs m) s s' (Gam m e s) (gm 1) α e y.1).add (S2_meas (hs m) s s' (Gam m e s) (gm 2) α e y.1))
  obtain ⟨v,hv⟩ : ∃ v : ℝ, v = |HR.varpi Cs (1/2) c.ν δ₀ R₀ (1/2)| := ⟨_,rfl⟩
  let Bd : HB d J → ℝ := fun γ => (M * (Kt + Kt) * 2 + M * (2*Kt) * 2) * (Phys.nE γ.1 : ℝ) + (M * (Kt + Kt) * (2*v) + M * (2*Kt))
  have BdI : Integrable Bd 𝓁 := (W.nev.const_mul _).add (integrable_const _)
  have bound : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ᵐ γ ∂𝓁, ‖Er m γ‖ ≤ Bd γ := by
    filter_upwards [eventually_gt_atTop 0, part_edge (FH.W14.coupA b ε hor d h₂) h₂ hD he hmom hloc h9 hν hδ hC,
      Se_dom (d := d) (J := J) (R := R₀) hν hδ hC] with m hm0 hpe hdom hd
    filter_upwards [hTz] with γ hγ
    refine (EA_le h₂ F hF f o hD he hmom hloc h9 hν hδ hC hr h8 hm0 hd (hE m) hγ (hpe hd γ hγ) Kt0 (add_nonneg Kt0 Kt0) (fun e s k => row hγ _ _)
      fun e s k => (norm_sub_le _ _).trans (add_le_add (row hγ _ _) (row hγ _ _))).trans ?_
    have q := mul_le_mul_of_nonneg_left (hdom γ) (mul_nonneg M0 (mul_nonneg two_pos.le Kt0))
    have eA : Ab Cs c.ν δ₀ R₀ γ = 2 * (Phys.nE γ.1 : ℝ) + 2 * v := by rw [hv]; rfl
    rw [eA, ← hM]
    change _ ≤ (M * (Kt + Kt) * 2 + M * (2*Kt) * 2) * (Phys.nE γ.1 : ℝ) + (M * (Kt + Kt) * (2*v) + M * (2*Kt))
    linarith
  have small : ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ γ, Er m γ ∂𝓁‖ < g := by
    refine dct J BdI ErM bound ?_ hg
    filter_upwards [hTz, FH.K9.goods_ae (h₂ := h₂) hD he hmom, FH.K9.closed_ae (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N),
        Se_zero (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N) (R := R₀) hν hδ hC] with γ hγ hg' hcl hSe
    intro r hr0
    have aN := Ab_nn Cs c.ν δ₀ R₀ γ
    have δ0 : 0 < r / (3 * (M+1) * (Ab Cs c.ν δ₀ R₀ γ + 1)) := by positivity
    have σ0 : 0 < r / (3 * (M+1) * (2*Kt + 1)) := by positivity
    filter_upwards [eventually_all.2 fun e => FH.K9.osc (FH.W14.coupA b ε hor d h₂) h₂ hD he hmom hloc h9 hν hδ hC hg' hcl (f e) δ0, eventually_gt_atTop 0,
      part_edge (FH.W14.coupA b ε hor d h₂) h₂ hD he hmom hloc h9 hν hδ hC, hSe.eventually (gt_mem_nhds σ0)] with m h1 hm0 hpe hS hd
    refine (EA_le h₂ F hF f o hD he hmom hloc h9 hν hδ hC hr h8 hm0 hd (hE m) hγ (hpe hd γ hγ) Kt0 δ0.le (fun e s k => row hγ _ _)
      fun e s k => ?_).trans_lt ?_
    · have := h1 e hd 1 le_rfl s k k.isLt
      unfold Ga Gc
      rwa [sub_sub_sub_cancel_right]
    · have s0 := Se_nn Cs c.ν δ₀ R₀ (J/m) γ
      rw [← hM]
      have a1 : r / (3 * (M+1) * (Ab Cs c.ν δ₀ R₀ γ + 1)) * (3 * (M+1) * (Ab Cs c.ν δ₀ R₀ γ + 1)) = r := div_mul_cancel₀ _ (by positivity)
      have a2 : Se Cs c.ν δ₀ R₀ (J/m) γ * (3 * (M+1) * (2*Kt+1)) < r := (lt_div_iff₀ (by positivity)).1 hS
      generalize r / (3 * (M+1) * (Ab Cs c.ν δ₀ R₀ γ + 1)) = δ at a1 δ0
      generalize Se Cs c.ν δ₀ R₀ (J/m) γ = σ at a2 s0
      generalize Ab Cs c.ν δ₀ R₀ γ = B at a1 aN
      have b1 : M * (δ * B) ≤ (M+1) * (δ * (B + 1)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) δ0.le) (mul_nonneg δ0.le aN) (by linarith)
      have b2 : M * (2 * Kt * σ) ≤ (M+1) * ((2 * Kt + 1) * σ) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) s0) (mul_nonneg (by linarith) s0) (by linarith)
      linarith
  filter_upwards [small, eventually_gt_atTop 0, ErM, bound] with m hsm hm0 hEm hbd hd
  have ZM (α : Lab' b ε P hor d J c R₀ N) (i : AV d J) : AEStronglyMeasurable (ZA h₂ F hF f o m α i) 𝓁 := by
    refine avB_meas fun s s' => S2_meas (hs m) s s' (fun k => ?_) (gz_meas h₂ F hF f W.curr hm0 hd s' 0 α i.2.1 i.2.2) α _ _
    split_ifs
    · exact Gcm m _ _ _
    · exact aestronglyMeasurable_const
  let B0 := book F hF
  let V : Lab' b ε P hor d J c R₀ N → AV d J → HB d J → ℂ := fun α => ZA h₂ F hF f o m α
  have ent (α : Lab' b ε P hor d J c R₀ N) : J86M.AVEntry (path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂) f o B0 cs.primitive α (V α) :=
    fun (i : AV d J) _ => ⟨ZM α i, hTz.mono fun γ hγ =>
      ZA_rep h₂ F hF f o hD he hmom hloc h9 hν hδ hC hr h8 hm0 hd (hE m) hγ (fun e u => row hγ e u) hc α i⟩
  refine ⟨_,⟨V, fun α => ent α,rfl⟩,?_⟩
  have h1 (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l 2 γ)
      (Interface.law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l
  have h2 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l 2 γ
      ∂Interface.law b ε P hor d J c R₀ N = ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l 2 γ
      ∂Interface.law b ε P hor d J c R₀ N := by
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI m s s' e e' k l]
  let Sv : HB d J → ℂ := fun γ => ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i : AV d J, ZA h₂ F hF f o m α i γ
  let T : HB d J → ℂ := fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l 2 γ
  have iT : Integrable T 𝓁 :=
    (integrable_finset_sum Finset.univ fun s _ => integrable_finset_sum Finset.univ fun s' _ => h1 s s').div_const _
  have iE : Integrable (Er m) 𝓁 := BdI.mono' (hEm hd) (hbd hd)
  have eq : ∀ᵐ γ ∂𝓁, Sv γ = T γ - Er m γ := by
    filter_upwards [hTz] with γ hγ
    have := two_eq h₂ F hF f o hD he hmom hloc h9 hν hδ hC hm0 hd hγ (hz m)
    exact eq_sub_of_add_eq this.symm
  have h3 : T4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m 2 = (∫ γ, T γ ∂𝓁).re := by
    unfold T4
    simp only [h2]
    rw [avB_int h1]
  have h4 : (∫ ω, ∑' α : Lab' b ε P hor d J c R₀ N, J86M.avValue (path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂) B0 α (V α) ω
      ∂(path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).ℙ).re = (∫ γ, Sv γ ∂𝓁).re := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hTz] with γ hγ
    refine (tsum_fintype (β := Lab' b ε P hor d J c R₀ N) _).trans (Finset.sum_congr rfl fun α _ => ?_)
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ZA_zero h₂ F hF f o W.ev W.den hm0 hd α hγ hi
  rw [h3]
  refine le_trans ?_ (add_le_add_right h4.symm.le g)
  rw [integral_congr_ae eq, integral_sub iT iE, Complex.sub_re]
  have h6 := (Complex.re_le_norm _).trans (hsm hd).le
  linarith

/-- **`ItemAV` 2 for the actual model**, from `EarlierT` and (H12) at the retained histories; the only demand on the costs is
1 ≤ cs.primitive -/
theorem itemAV2 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (Cs δ₀ : ℝ), 0 ≤ Cs → 0 ≤ δ₀ →
      H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀ →
      ∀ (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), 1 ≤ cs.primitive →
      FH.V84KW.SAV 2 b ε P hor d J c R₀ N h₂ (book F hF) f o cs := by
  obtain ⟨R₁,h1,H1⟩ := FH.W19.prep hD c hc A hA
  obtain ⟨R₂,-,H2⟩ := _root_.RQ.keepT hD c hc A 8 hA
  refine ⟨max R₁ R₂,h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF h8 f o cs hcs
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  have W := H1 R₀ (le_of_max_le_left hR) ε b P hor d J e0 hσ hτ hd h4 N hN he h₂
  obtain ⟨h,HK⟩ := H2 R₀ (le_of_max_le_right hR)
  have k (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (W.cut (T := Bool) (by simp) 1 u hu) N hN he
  exact itemAV2_of h₂ F hF f o hD he W h9 hc.n.1 hδ hC h8
    (fun k' s x s0 s1 => FH.V84KF.B_measT hD h₂ (fun u hu => FH.V84KF.tameT_of (k u hu)) k' s x s0 s1) cs hcs

/-! ### the call sites -/
section wire
open FH.V84KW
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **item 2 at the call sites** -/
theorem sav2 (hD : D.Good) : NeedAt rk b cst hor (SAV (D := D) 2) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := itemAV2 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o cs hk.2.2.2.1⟩
/-- **item 3 at the call sites** -/
theorem sav3 (hD : D.Good) : NeedAt rk b cst hor (SAV (D := D) 3) := FH.RQ.sav3_of (sav2 hD)

omit [FHGR.U.Item3] in
theorem sav2U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAV 2) :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @sav2 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
omit [FHGR.U.Item3] in
theorem sav3U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAV 3) :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @sav3 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
end wire
end FH.I1
#print axioms FH.I1.itemAV2_of
#print axioms FH.I1.itemAV2
#print axioms FH.I1.sav2
#print axioms FH.I1.sav3
#print axioms FH.I1.sav2U
#print axioms FH.I1.sav3U
