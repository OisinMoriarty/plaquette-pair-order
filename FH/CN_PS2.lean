/-
FH.CN_PS2: copy of the THEOREMS of FH.PF_S2 for the corrected local condition `LCrS` (class `StartS`, FH.CN_Sep); the definitions are those of FH.PF_S2. No axioms, no `sorry`.
-/
import FH.PF_S2
import FH.CN_PSng
import FH.CN_PSn3
import FH.CN_PS3
import FH.CN_PS1
import FH.CN_C10
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF.CN
open FH.C FH.PB FH.R5  FH.BR Classical
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F) (ev : Ev M mG g)
  {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) {K : ℝ≥0} (hE : EO mG g (dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y) K)
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
include hM hc th hk st hy in
theorem aLs : ∀ p, SigmaFinite (aL U F RR (2 ^ j) c.c₀ p).π := fun p => by haveI := ((aL_LS (U := U) hM hc th hk st hy).lo p).prob; infer_instance
include hM hc th hk st hy ev hE in
theorem step1 (hF : LS mG agree y F.lab) : Zs F.lab (fun a => (F.lab a).S) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y =
    ∑' x : Ls (Pp F (2 ^ j)), ((wf x.1 : ℝ) : ℂ) * ph U F RR (2 ^ j) c.c₀ (dn U VV y) y x.2 := by
  have fin := ph_fin hM hc th hk st ev hy hE
  obtain ⟨m1, m2⟩ := merge (fun {I} [Fintype I] (p : I → F.ι ⊕ {a : F.ι // Elig (2 ^ j) (F.lab a)}) => ph U F RR (2 ^ j) c.c₀ (dn U VV y) y p) (fun σ p => ph_inv (aLs hM hc th hk st hy) σ p) fin
  have s : Summable fun z : Ls F.ι × Ls {a : F.ι // Elig (2 ^ j) (F.lab a)} => (((wf z.1.1 * wf z.2.1 : ℝ≥0) : ℝ) : ℂ) * ph U F RR (2 ^ j) c.c₀ (dn U VV y) y (mrg z) := by
    refine sm (ne_of_eq_of_ne ?_ (m1 ▸ fin))
    refine tsum_congr fun z => ?_
    rw [enorm_mul]; congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [m2, s.tsum_prod]
  unfold Zs
  refine tsum_congr fun A => ?_
  rw [st1a hM hc th hk st ev hy hE A, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  push_cast; ring
/-! ## clusters -/
section cl
variable (F) (R : ℝ) (W : ℕ)
theorem kp_inj : Function.Injective (kp F R W) := by
  rintro (q | p) (q' | p') h
  · have := congrArg Subtype.val h; exact congrArg _ (Subtype.ext this)
  · have h1 : q.1.1 = 1 := congrArg (fun z => z.1.1) h; have := q.2.1; omega
  · have h1 : 1 = q'.1.1 := congrArg (fun z => z.1.1) h; have := q'.2.1; omega
  · have h1 := congrArg Subtype.val h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
    exact congrArg _ (congrFun h2 0)
theorem kp1 (C : Cls (ad F R W)) (h : C.1.1 = 1) : ∃ u, kp F R W u = C := by
  obtain ⟨⟨m, f⟩, h3, h4⟩ := C
  subst h
  exact ⟨.inr (f 0), Subtype.ext (by show (⟨1, fun _ => f 0⟩ : Ls (Pp F W)) = ⟨1, f⟩; congr 1; exact funext fun i => by rw [Subsingleton.elim i 0])⟩
variable {F R W} (U : Pot M) (c₀ : ℝ)
theorem tI_mem (u : I1 F R W) (z : M.Cell) : z ∈ tI U c₀ u ↔ ∃ a, z ∈ tS R W (Particle.lab (F := F) (W := W) ((kp F R W u).1.2 a)) := by
  rcases u with q | p
  · show z ∈ Finset.univ.biUnion _ ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; rfl
  · exact ⟨fun h => ⟨(0 : Fin 1), h⟩, fun ⟨_, h⟩ => h⟩
theorem tI_dj (u v : I1 F R W) : Disjoint (tI U c₀ u) (tI U c₀ v) ↔ ∀ a b, ¬ ad F R W ((kp F R W u).1.2 a) ((kp F R W v).1.2 b) := by
  unfold ad; simp only [not_not]
  constructor
  · intro h a b
    exact Finset.disjoint_left.2 fun z h1 h2 => Finset.disjoint_left.1 h ((tI_mem U c₀ u z).2 ⟨a, h1⟩) ((tI_mem U c₀ v z).2 ⟨b, h2⟩)
  · intro h
    refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨a, ha⟩ := (tI_mem U c₀ u z).1 h1
    obtain ⟨b, hb⟩ := (tI_mem U c₀ v z).1 h2
    exact Finset.disjoint_left.1 (h a b) ha hb
end cl
include hM hc th hk st in
theorem sub_ : Sub F RR (2 ^ j) := fun a => by
  unfold tS; split_ifs with h
  · exact S32 hM hc th hk st h
  · exact subset_rfl
theorem tru_sub {R : ℝ} {W : ℕ} (hs : Sub F R W) (p : Pp F W) : (Particle.lab (F := F) (W := W) p).S ⊆ tS R W (Particle.lab (F := F) (W := W) p) := by rcases p with a | a <;> exact hs _
theorem in_cl {R : ℝ} {W : ℕ} (u : I1 F R W) (a b) (hab : a ≠ b) (h1 : Particle.tru (F := F) (W := W) ((kp F R W u).1.2 a) = true) (h2 : Particle.tru (F := F) (W := W) ((kp F R W u).1.2 b) = true) :
    Disjoint (Particle.lab (F := F) (W := W) ((kp F R W u).1.2 a)).S (Particle.lab (F := F) (W := W) ((kp F R W u).1.2 b)).S := by
  rcases u with q | p
  · exact q.2.2.2 a b hab h1 h2
  · exact absurd (Subsingleton.elim (α := Fin 1) a b) hab
/-- the members of a list of clusters -/
theorem cm_flt {R : ℝ} {W : ℕ} (hs : Sub F R W) {n : ℕ} (z : Fin n → I1 F R W) (h : ∀ i l, i ≠ l → ∀ a b, ¬ ad F R W ((kp F R W (z i)).1.2 a) ((kp F R W (z l)).1.2 b)) : Cm (flt fun i => kp F R W (z i)) := by
  rintro ⟨i, a⟩ ⟨l, b⟩ hne h1 h2
  by_cases hil : i = l
  · subst hil
    exact in_cl (z i) a b (fun h => hne (by rw [h])) h1 h2
  · have := h i l hil a b
    unfold ad at this; rw [not_not] at this
    exact this.mono (tru_sub hs _) (tru_sub hs _)
include hM hc th hk st hy in
theorem Te_clu {E : M.Hist → ML M → ℂ} {n : ℕ} (z : Fin n → I1 F RR (2 ^ j)) : ((wf n : ℝ) : ℂ) * Te (fun i => lI U c.c₀ (z i)) E y = ((wF (⟨n, fun i => kp F RR (2 ^ j) (z i)⟩ : Ls (Cls (ad F RR (2 ^ j)))) : ℝ) : ℂ) * Te (fun s => aL U F RR (2 ^ j) c.c₀ (flt (fun i => kp F RR (2 ^ j) (z i)) s)) E y := by
  have hP : ∀ p, IsProbabilityMeasure (aL U F RR (2 ^ j) c.c₀ p).π := fun p => ((aL_LS (U := U) hM hc th hk st hy).lo p).prob
  have fm : ∀ i, Fam1 y (lI U c.c₀ (z i)) (fun a => aL U F RR (2 ^ j) c.c₀ ((kp F RR (2 ^ j) (z i)).1.2 a)) ((wf (kp F RR (2 ^ j) (z i)).1.1 : ℝ) : ℂ) := fun i => by
    rcases z i with q | p
    · have h := clu1 (y := y) (U := U) (c₀ := c.c₀) q (fun a => (part_ok hM hc th hk st (q.1.2 a)).prob) fun a k => ((part_ok hM hc th hk st (q.1.2 a)).tri k).1
      have e : ((wf (kp F RR (2 ^ j) (.inl q)).1.1 : ℝ) : ℂ) = ((q.1.1.factorial : ℂ)⁻¹) := by unfold wf; push_cast; rfl
      rw [e]; exact h
    · have h := one1 (y := y) (aL U F RR (2 ^ j) c.c₀ p) (aL U F RR (2 ^ j) c.c₀ p) rfl (hP p)
      have e : ((wf (kp F RR (2 ^ j) (.inr p)).1.1 : ℝ) : ℂ) = 1 := by unfold wf kp; simp
      rw [e]; exact h
  rw [Te_flt (P := fun s => aL U F RR (2 ^ j) c.c₀ (flt (fun i => kp F RR (2 ^ j) (z i)) s)) fm fun s => hP _]
  unfold wF; push_cast; ring
include hM hc th hk st hy ev hE in
/-- **Step 2 of Theorem C.5** -/
theorem step2 : ∑' x : Ls (Pp F (2 ^ j)), ((wf x.1 : ℝ) : ℂ) * ph U F RR (2 ^ j) c.c₀ (dn U VV y) y x.2 = Zs (lI (F := F) (R := RR) (W := 2 ^ j) U c.c₀) (tI U c.c₀) (dn U VV y) y := by
  have hs := sub_ hM hc th hk st
  obtain ⟨-, m2⟩ := clust (adj := ad F RR (2 ^ j)) (fun a b h h' => h h'.symm) (fun {I} [Fintype I] (p : I → F.ι ⊕ {a : F.ι // Elig (2 ^ j) (F.lab a)}) => ph U F RR (2 ^ j) c.c₀ (dn U VV y) y p) (fun σ p => ph_inv (aLs hM hc th hk st hy) σ p) (ph_fin hM hc th hk st ev hy hE)
  rw [m2]
  unfold Zs
  have pw : ∀ x : Ls (I1 F RR (2 ^ j)), ((wf x.1 : ℝ) : ℂ) * zt (lI U c.c₀) (tI U c.c₀) (dn U VV y) y x.2 ≠ 0 → ∀ i l, i ≠ l → ∀ a b, ¬ ad F RR (2 ^ j) ((kp F RR (2 ^ j) (x.2 i)).1.2 a) ((kp F RR (2 ^ j) (x.2 l)).1.2 b) := fun x h i l hil => by
    refine (tI_dj U c.c₀ _ _).1 ?_
    by_contra h'
    apply h; unfold zt; rw [if_neg fun hp => h' (hp hil), mul_zero]
  refine tsum_eq_tsum_of_ne_zero_bij (fun x => (⟨⟨x.1.1, fun i => kp F RR (2 ^ j) (x.1.2 i)⟩, pw x.1 x.2⟩ : Fms (ad F RR (2 ^ j)))) ?_ ?_ ?_
  · rintro ⟨⟨n, x⟩, hx⟩ ⟨⟨m, x'⟩, hx'⟩ h
    have h1 := congrArg Subtype.val h
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.1 h1
    subst h2
    have h4 := eq_of_heq h3
    have : x = x' := funext fun i => kp_inj F RR (2 ^ j) (congrFun h4 i)
    subst this; rfl
  · rintro ⟨⟨n, C⟩, hC⟩ hx
    have hx' : ph U F RR (2 ^ j) c.c₀ (dn U VV y) y (flt C) ≠ 0 := fun h => hx (by dsimp only; rw [h, mul_zero])
    have cm : Cm (flt C) := by by_contra h; exact hx' (by unfold ph; rw [if_neg h])
    have ex : ∀ k, ∃ u, kp F RR (2 ^ j) u = C k := fun k => by
      by_cases h2 : 2 ≤ (C k).1.1
      · refine ⟨.inl ⟨(C k).1, h2, (C k).2.2, fun a b hab h1 h2 => cm ⟨k, a⟩ ⟨k, b⟩ (fun h => hab (by simpa using h)) h1 h2⟩, rfl⟩
      · have h1 : (C k).1.1 = 1 := by have := (C k).2.1; omega
        exact kp1 F RR (2 ^ j) _ h1
    choose u hu using ex
    have eC : (fun i => kp F RR (2 ^ j) (u i)) = C := funext hu
    have hn : ((wf n : ℝ) : ℂ) * zt (lI U c.c₀) (tI U c.c₀) (dn U VV y) y u ≠ 0 := by
      have hp : Pairwise fun i l => Disjoint (tI U c.c₀ (u i)) (tI U c.c₀ (u l)) := fun i l hil => (tI_dj U c.c₀ _ _).2 (by have := hC i l hil; dsimp only at this; rw [← hu i, ← hu l] at this; exact this)
      unfold zt; rw [if_pos hp, Te_clu hM hc th hk st hy u]
      have : ph U F RR (2 ^ j) c.c₀ (dn U VV y) y (flt C) = Te (fun s => aL U F RR (2 ^ j) c.c₀ (flt C s)) (dn U VV y) y := by unfold ph; rw [if_pos cm]
      rw [eC, ← this]; exact hx
    exact ⟨⟨⟨n, u⟩, hn⟩, Subtype.ext (by dsimp only; rw [eC])⟩
  · rintro ⟨⟨n, x⟩, hx⟩
    have p := pw ⟨n, x⟩ hx
    dsimp only at p ⊢
    have hp : Pairwise fun i l => Disjoint (tI U c.c₀ (x i)) (tI U c.c₀ (x l)) := fun i l hil => (tI_dj U c.c₀ _ _).2 (p i l hil)
    unfold ph zt
    rw [if_pos (cm_flt hs x p), if_pos hp]
    exact (Te_clu hM hc th hk st hy x).symm
end FH.PF.CN
#print axioms FH.PF.CN.step1
#print axioms FH.PF.CN.step2
