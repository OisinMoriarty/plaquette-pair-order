/-
K8_Three. Term (iii) of (H19): the packets of `K9.Xb` (ordinary events times the second density block) and `K9.Zb`
(corrections times that block), pointwise at retained histories.
  near_pt     the density time pt J m cc r k, cc ≥ 1, J ≤ m, lies in a closed cell reached by `nearby` from the cell of the bin
  Gb_sample   the second density block of one bin and sign is a legal sample
  Xb_packet   the `bare` packet of `J86S.Third.Valid`, mass = number of ordinary events of the bond in the cell
  Zb_corr     the `corr` packet, mass ≤ F a, and 0 off the legs
  zero_cut    the hypothesis `hz` (H.8(a) for the families cut into bins) from `EarlierT`, for all m at one threshold
Used of the costs: 1 ≤ cs.density for both, 1 ≤ cs.current for Zb.
-/
import FH.K9_Ev
import FH.V84K_Zero
import FH.I4_Grid
open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.K9
open FH.V84K (LDom Tz KK DenLoc cl cl_units ZeroT)
open FH.Q84.Need (cutO cutV)

/-! ### cells of the density times -/
theorem near_pt {J m : ℕ} [NeZero J] (hm : 0 < m) (hd : J ∣ m) {cc : ℝ} (hc : 1 ≤ cc) (r : Bool) (k : Fin (m^2)) :
    ∃ t : Fin J, J86.E.Included (J86.E.nearby J) (kc J k) t ∧ (t:ℝ) ≤ FH.V84S.pt J m cc r k ∧ FH.V84S.pt J m cc r k ≤ t + 1 := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
  obtain ⟨t, ht, h1, h2⟩ := FH.I4.wrap_cell (J := J) (rawk J m cc r k)
  refine ⟨t, FH.I4.near_of ht ?_, h1, h2⟩
  obtain ⟨a1, a2⟩ := K9.raw_cell hJ hm hd hc r (k:ℕ)
  have q1 : (J:ℝ) / m ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast Nat.le_of_dvd hm hd
  rw [kc_val hm hd]
  have f1 : ((ucell J m k : ℕ) : ℤ) - 1 ≤ ⌊rawk J m cc r k⌋ := Int.le_floor.2 (by push_cast; linarith)
  have f2 : ⌊rawk J m cc r k⌋ < ((ucell J m k : ℕ) : ℤ) + 2 := Int.floor_lt.2 (by push_cast; linarith)
  omega

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {l : Link d → E} {m : ℕ}
  {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
  {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hden : DenLoc b ε P hor d J c R₀ N)
  (hz : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
  {γ : HB d J} (hγ : γ ∈ Tz d J) (hm : 0 < m) (hd : J ∣ m) {A : ℝ} (hA : 1 ≤ A)
include hF h8 hp hden hz hγ hm hd hA

/-- **the second density block of one bin is a sample** -/
theorem Gb_sample (s s' : Bool) (k : Fin (m^2)) (e : Link d) :
    J86.E.Sample (book F hF) f A (J86.E.nearby J) (kc J k) (kc J k) e e (Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ) := by
  obtain ⟨t, h1, h2, h3⟩ := near_pt hm hd le_rfl s k
  obtain ⟨t', g1, g2, g3⟩ := near_pt hm hd one_le_two s' k
  refine ⟨t, t', KK b ε P hor c R₀ N (Readout.sample (u3 J m s s' k) (u3_mem J m s s' k)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) 1 3 false true γ, h1, g1, fun a => ?_, ?_⟩
  · exact V84K.kk_vv hF hγ (fun a => h8.dom _ _ _ (cut_pr hp (by simp; norm_num) m _ _) a γ hγ ∅) hden (hz _ _) (by decide) h2 h3 g2 g3 hA a
  · exact V84K.blk_sum _ _ _ γ (i := 1) (j := 3) (by decide) false true _ (f e) (f e) rfl rfl

/-- an average over the signs of weighted samples of one cell -/
theorem pack (q : Fin J) (e : Link d) (w : Bool → Bool → Fin (m^2) → ℂ) {M : ℝ}
    (hM : ∀ s s', ∑ k, (if kc J k = q then ‖w s s' k‖ else 0) ≤ M) :
    J86.E.Packet (J86.E.Sample (book F hF) f A (J86.E.nearby J) q q e e) M
      (avB fun s s' => ∑ k, if kc J k = q then w s s' k * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ else 0) := by
  have h := J86.E.Packet.finite (ok := J86.E.Sample (V := ℂ) (book F hF) f A (J86.E.nearby J) q q e e) (𝕜 := ℂ)
    (Finset.univ.filter fun x : (Bool × Bool) × Fin (m^2) => kc J x.2 = q) (fun x => w x.1.1 x.1.2 x.2 / 4)
    (fun x => Gb b ε P hor J c R₀ N ρ τ f l m x.1.1 x.1.2 x.2 e γ) fun x hx => by
      have := Gb_sample (f := f) (l := l) hF h8 hp hden hz hγ hm hd hA x.1.1 x.1.2 x.2 e
      rwa [(Finset.mem_filter.1 hx).2] at this
  have e1 : ∑ x ∈ Finset.univ.filter (fun x : (Bool × Bool) × Fin (m^2) => kc J x.2 = q), (w x.1.1 x.1.2 x.2 / 4) •
      Gb b ε P hor J c R₀ N ρ τ f l m x.1.1 x.1.2 x.2 e γ =
      avB fun s s' => ∑ k, if kc J k = q then w s s' k * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    unfold avB
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [smul_eq_mul]; ring
    · simp
  rw [e1] at h
  refine h.mono ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e2 (s s' : Bool) : ∑ k, (if kc J k = q then ‖w s s' k / 4‖ else 0) ≤ M / 4 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hM s s') (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [norm_div]; norm_num
    · simp
  refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => e2 s s').trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; norm_num; ring

/-- **(iii), ordinary events**: `bare` of `J86S.Third.Valid` at one history -/
theorem Xb_packet (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (q : Fin J) (e : Link d) :
    J86.E.Packet (J86.E.Sample (book F hF) f A (J86.E.nearby J) q q e e) (evs (onLink e) q 0 1 γ.1)
      (Xb b ε P hor J c R₀ N ρ τ f l m q e γ) := by
  refine pack (f := f) (l := l) hF h8 hp hden hz hγ hm hd hA q e (fun _ _ k => Sb J ρ f l m k e γ) fun _ _ => le_of_eq ?_
  rw [← Sb_cell hm hd q e γ]
  refine Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [Sb_eq lo, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sb_nn k e γ)]

/-- **(iii), corrections**: `corr` of `J86S.Third.Valid` at one history -/
theorem Zb_corr (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (lv : ∀ s v e, τ s v (l e) = 0)
    (hev : EvLoc b ε P hor d J c R₀ N) {G : ℝ} (hG : 1 ≤ G) (a : Lab' b ε P hor d J c R₀ N) (q : Fin J) (e : Link d) :
    J86.E.LCorr (book F hF) G a (book F hF) f A (J86.E.nearby J) q e (Zb b ε P hor J c R₀ N ρ τ f l m a q e γ) := by
  by_cases h : (e,q) ∈ J86S.legs (book F hF) a
  · refine ⟨F a.1, ?_, le_mul_of_one_le_left (hF _) hG, fun _ => ?_⟩
    · refine pack (f := f) (l := l) hF h8 hp hden hz hγ hm hd hA q e (fun s s' k => co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e)) fun s s' => ?_
      refine (Finset.sum_le_sum fun k _ => ?_).trans (co_sum (l := l) hF h8 hp hγ s s' a e (fun k => s0 l m k e) fun k => by simp [s0])
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _
    · exact .inl ((J86S.mem_legs _).1 h)
  · refine ⟨0, ?_, mul_nonneg (zero_le_one.trans hG) (hF _), fun h0 => absurd h0 (lt_irrefl _)⟩
    have : Zb b ε P hor J c R₀ N ρ τ f l m a q e γ = 0 := avB_zero fun s s' => Finset.sum_eq_zero fun k _ => by
      split_ifs with hk
      · rw [Zb_zero hF lo lv hev hden hm hd a hγ h s s' k hk, zero_mul]
      · rfl
    rw [this]; exact .zero
omit hF h8 hp hden hz hγ hm hd hA in
/-- H.8(a) for the cut families -/
theorem zero_cut (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d → ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      ∀ (E T' : Type) [Fintype E] [Fintype T'] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ 8 → ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) := by
  obtain ⟨R₁, h1, H⟩ := V84K.zeroT hD c hc A 8 hA
  exact ⟨R₁, h1, fun R₀ hR ε b P hor d J _ _ e0 hσ hd h4 N hN he E T' _ _ r ρ τ hp m u hu =>
    H R₀ hR ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (cut_pr hp (by simp; norm_num) m u hu) N hN he⟩
end FH.K8
#print axioms FH.K8.Xb_packet
#print axioms FH.K8.zero_cut
#print axioms FH.K8.Gb_sample
#print axioms FH.K8.Zb_corr
