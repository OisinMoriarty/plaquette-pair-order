/-
I6_Item8. `V84K.ItemAVV` for n = 8 and n = 9 (v27 l. 2384-2410, u{0,1,3} A' and
u{1,2,3} A) for the actual couplings `coupA`, family `ro3`, `ve3`; regional form
and the form `NeedAt` of the call sites. The only demand on the costs is
1 ≤ cs.primitive. The edge bins enter the error γ only.
-/
import FH.I6_Val
import FH.I4_Coef
import FH.W19_Prep
import FH.W19_Lift
import FH.R20_All

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.J86M
open FH.V84K (LDom Tz DenLoc ZeroT ItemAVV)
open FH.Q84.Need (cutO cutV)
open FH.I1 (Relates gz loc part Part W1 W1_nn)
open FH.K8 (Se Se_nn Se_meas)
open _root_.RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {h₂ : 2 ≤ d} {Cs δ₀ : ℝ}
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂
local notation "𝓁" => Interface.law b ε P hor d J c R₀ N

theorem fun_of (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) (m : ℕ) : Fun b ε P hor d J c R₀ N h₂ m :=
  ⟨H.ev, H.den, fun u hu => H.zero _ _ _ (H.cut (by simp) m u hu)⟩

section bound
variable (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a)
  (h8 : LDom b ε P hor d J c R₀ N 8 F)
include H hF h8

theorem bins_le {m : ℕ} (s s' : Bool) (w : Fin (m^2) → ℝ) {C : ℝ} (hw : Part w (fun l : Fin (m^2) => V84S.pt J m 1 s' l) C)
    (α) (e : Link d) (x y : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ k, ‖∑ l, (w l : ℂ) * tr b ε P hor c R₀ N h₂ m s s' k l α e x y γ‖ ≤ F α * C :=
  tri_bound hF h8 H.rel (H.cut (by simp) m _ _) s s' w hw α _ _ _ hγ

theorem V8_le {m : ℕ} (f : Link d → HI.Site d → ℝ) (ctr) (α) (i : AVV d J) {γ : HB d J} (hγ : γ ∈ Tz d J) {C : ℝ}
    (hw : ∀ s', Part (gw b ε P hor c R₀ N h₂ m s' i.2.2.2 0 (fun e => f e i.2.2.1 - f e ctr) γ) (fun l : Fin (m^2) => V84S.pt J m 1 s' l) C) :
    ‖V8 b ε P hor c R₀ N h₂ f m ctr α i γ‖ ≤ F α * C := by
  refine avB_norm fun s s' => ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  refine le_trans ?_ (bins_le H hF h8 s s' _ (hw s') α (idx i.1).1 i.2.1.1 i.2.2.1 hγ)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem Pz_le {m : ℕ} (s s' : Bool) (κ : ℕ) (z : Fin 3) (w : Link d → ℝ) (α) (e : Link d) (x y : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) {C : ℝ}
    (hw : Part (gw b ε P hor c R₀ N h₂ m s' κ z w γ) (fun l : Fin (m^2) => V84S.pt J m 1 s' l) C) :
    ‖Pz b ε P hor c R₀ N h₂ m s s' κ z w α e x y γ‖ ≤ F α * C :=
  (norm_sum_le _ _).trans (bins_le H hF h8 s s' _ hw α e x y hγ)
end bound

/-- total mass of the edge error -/
def Wt8 [Fintype (Lab' b ε P hor d J c R₀ N)] (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (f : Link d → HI.Site d → ℝ) : ℝ :=
  ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ x, ∑ y, |f e x| * ∑ _κ : Fin J, (F α.1 * W1 (fun e => f e y) + F α.1 * W1 (fun e => f e y))

theorem Er_le [Fintype (Lab' b ε P hor d J c R₀ N)] (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a)
    (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (f : Link d → HI.Site d → ℝ) {γ : HB d J} (hγ : γ ∈ Tz d J) {S : ℝ}
    (hw : ∀ (w : Link d → ℝ) (κ : ℕ), κ < J → ∀ s' z, z ≠ 0 → Part (gw b ε P hor c R₀ N h₂ m s' κ z w γ) (fun l : Fin (m^2) => V84S.pt J m 1 s' l) (W1 w * S)) :
    ‖Er b ε P hor c R₀ N h₂ f m γ‖ ≤ Wt8 F f * S := by
  refine avB_norm fun s s' => ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  unfold Wt8
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => (norm_add_le _ _).trans ?_)
  rw [add_mul, mul_assoc]
  exact add_le_add (Pz_le H hF h8 s s' κ 1 _ α.1 e x y hγ (hw _ κ κ.isLt s' 1 (by decide))) (Pz_le H hF h8 s s' κ 2 _ α.1 e x y hγ (hw _ κ κ.isLt s' 2 (by decide)))

/-! ### measurability -/
section meas
variable (H : FH.W19.Prep b ε P hor d J c R₀ N h₂)
include H
theorem gw_meas {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s : Bool) (κ : ℕ) (z : Fin 3) (w : Link d → ℝ) (l : Fin (m^2)) :
    AEStronglyMeasurable (fun γ => (gw b ε P hor c R₀ N h₂ m s κ z w γ l : ℂ)) 𝓁 := by
  refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
  unfold gw gz
  split_ifs with hl
  · have h0 := (FH.I1.part_loc jp hm hd s κ z l hl).1
    have h1 : 0 ≤ loc J m κ (l+1) := h0.trans (FH.I1.loc_mono κ (Nat.le_succ _))
    unfold HR.Path.X HR.Path.inc
    exact Finset.aestronglyMeasurable_fun_sum _ fun e _ => ((H.curr e κ _ h1).sub (H.curr e κ _ h0)).const_mul _
  · exact aestronglyMeasurable_const

theorem tr_meas (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α) (e : Link d) (x y : HI.Site d) :
    AEStronglyMeasurable (fun γ => tr b ε P hor c R₀ N h₂ m s s' k l α e x y γ) 𝓁 := H.coef (by simp) m _ _ α _

theorem V8_meas {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (ctr) (α) (i : AVV d J) :
    AEStronglyMeasurable (V8 b ε P hor c R₀ N h₂ f m ctr α i) 𝓁 := by
  unfold V8 avB
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => AEStronglyMeasurable.const_mul ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  split_ifs
  · exact Finset.aestronglyMeasurable_fun_sum _ fun l _ => (gw_meas H hm hd _ _ _ _ l).mul (tr_meas H m s s' k l α _ _ _)
  · exact aestronglyMeasurable_const

omit H in
theorem sum_meas {Ω A E X T : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype A] [Fintype E] [Fintype X] [Fintype T] (g : E → X → ℂ)
    (p q : Bool → Bool → A → E → X → X → T → Ω → ℂ) (hp : ∀ s s' a e x y κ, AEStronglyMeasurable (p s s' a e x y κ) μ)
    (hq : ∀ s s' a e x y κ, AEStronglyMeasurable (q s s' a e x y κ) μ) :
    AEStronglyMeasurable (fun γ => avB fun s s' => Complex.I * ∑ a, ∑ e, ∑ x, ∑ y, g e x * ∑ κ, (p s s' a e x y κ γ + q s s' a e x y κ γ)) μ := by
  unfold avB
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => AEStronglyMeasurable.const_mul ?_ _
  exact Finset.aestronglyMeasurable_fun_sum _ fun α _ => Finset.aestronglyMeasurable_fun_sum _ fun e _ => Finset.aestronglyMeasurable_fun_sum _ fun x _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun y _ => AEStronglyMeasurable.const_mul (Finset.aestronglyMeasurable_fun_sum _ fun κ _ => (hp s s' α e x y κ).add (hq s s' α e x y κ)) _

theorem Pz_meas {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s s' : Bool) (κ : ℕ) (z : Fin 3) (w : Link d → ℝ) (α) (e : Link d) (x y : HI.Site d) :
    AEStronglyMeasurable (fun γ => Pz b ε P hor c R₀ N h₂ m s s' κ z w α e x y γ) 𝓁 :=
  Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ => (gw_meas H hm hd _ _ _ _ l).mul (tr_meas H m s s' k l α _ _ _)

theorem Er_meas [Fintype (Lab' b ε P hor d J c R₀ N)] {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) :
    AEStronglyMeasurable (Er b ε P hor c R₀ N h₂ f m) 𝓁 :=
  sum_meas (fun e x => (f e x : ℂ))
    (fun s s' (α : Lab' b ε P hor d J c R₀ N) e x y (κ : Fin J) γ => Pz b ε P hor c R₀ N h₂ m s s' κ 1 (fun e => f e y) α.1 e x y γ)
    (fun s s' (α : Lab' b ε P hor d J c R₀ N) e x y (κ : Fin J) γ => Pz b ε P hor c R₀ N h₂ m s s' κ 2 (fun e => f e y) α.1 e x y γ)
    (fun s s' α e x y κ => Pz_meas H hm hd s s' κ 1 _ α.1 e x y) (fun s s' α e x y κ => Pz_meas H hm hd s s' κ 2 _ α.1 e x y)
end meas

/-! ### the item -/
/-- the column has bounded increments -/
theorem col_bounds (Rg : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀) (f : Link d → HI.Site d → ℝ) (ctr) (yh : HI.Site d × Fin J) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    Bounds (fun s t => (𝐐).X (𝐐).A (fun e => f e yh.1 - f e ctr) yh.2 s t γ) (W1 (fun e => f e yh.1 - f e ctr) * FH.I1.Ab Cs c.ν δ₀ R₀ γ) := fun s t h0 h1 h2 =>
  FH.I1.X_le _ h₂ _ _ s t γ fun e => FH.I1.inc_le _ h₂ Rg.good Rg.early Rg.mom Rg.loc Rg.h9 Rg.ν Rg.δ Rg.C hγ e yh.2.isLt h0 h1 h2

theorem V8_rep (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) (Rg : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀)
    {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m) (hd : J ∣ m)
    (f : Link d → HI.Site d → ℝ) {K : ℝ} (hK : 1 ≤ K) (ctr) (α) (i : AVV d J) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    PairRep (fun _ _ => 1) (fun s t => (𝐐).X (𝐐).A (fun e => f e i.2.2.1 - f e ctr) i.2.2.2 s t γ) (V8 b ε P hor c R₀ N h₂ f m ctr α i γ) (K * F α) :=
  rep_one (col_bounds Rg f ctr i.2.2 hγ) (mul_nonneg (zero_le_one.trans hK) (hF α)) fun C' hC' =>
    (V8_le H hF h8 f ctr α i hγ (m := m) (C := C') fun s' I hI =>
      FH.I1.grid_sum jp hm hd s' i.2.2.2.isLt 0 (FH.I1.X_inc _ h₂ _ _ γ) hC' I hI).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hF α) hK) hC'.nonneg)

/-- the entries of the labels -/
theorem V8_entry (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) (Rg : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀)
    {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m) (hd : J ∣ m)
    (f : Link d → HI.Site d → ℝ) {K : ℝ} (hK : 1 ≤ K) (α : Lab' b ε P hor d J c R₀ N) :
    AVVEntry (𝐐) f (book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)) K α
      (V8 (J := J) b ε P hor c R₀ N h₂ f m ((book F hF : J86.Book d J (Lab' b ε P hor d J c R₀ N)).center α).1 α.1) := fun i _ =>
  ⟨V8_meas H hm hd f _ α.1 i, (RQ.law_ae b ε P hor d J c R₀ N).mono fun γ hγ => V8_rep H Rg hF h8 hm hd f hK _ α.1 i hγ⟩

set_option maxHeartbeats 1000000 in
/-- **`ItemAVV` 8** from the preparations -/
theorem item8_of [Countable (Lab' b ε P hor d J c R₀ N)] (H : FH.W19.Prep b ε P hor d J c R₀ N h₂) (Rg : Reg b ε P hor d J c R₀ A N h₂ Cs δ₀)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs) (hc : 1 ≤ cs.primitive) :
    ItemAVV (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs
      (fun e => (0,e)) (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) 8 := by
  intro g hg
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  have hTz : ∀ᵐ γ ∂𝓁, γ ∈ Tz d J := RQ.law_ae b ε P hor d J c R₀ N
  have W0 : 0 ≤ Wt8 F f := by
    unfold Wt8
    exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun κ _ => add_nonneg (mul_nonneg (hF _) (W1_nn _)) (mul_nonneg (hF _) (W1_nn _)))
  -- the edge error
  have edge : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ γ ∈ Tz d J, ‖Er b ε P hor c R₀ N h₂ f m γ‖ ≤ Wt8 F f * Se Cs c.ν δ₀ R₀ (J/m) γ := by
    filter_upwards [FH.I1.part_edge (FH.W14.coupA b ε hor d h₂) h₂ Rg.good Rg.early Rg.mom Rg.loc Rg.h9 Rg.ν Rg.δ Rg.C] with m h hd γ hγ
    exact Er_le H hF h8 f hγ fun w κ hκ s' z hz => h hd γ hγ w κ hκ s' z hz
  let X : ℕ → HB d J → ℂ := fun m => if 0 < m ∧ J ∣ m then Er b ε P hor c R₀ N h₂ f m else fun _ => 0
  have small : ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ γ, X m γ ∂𝓁‖ < g := by
    refine FH.I1.dct J (B := fun γ => Wt8 F f * (2 * FH.W13.Phys.nE γ.1 + 1)) ?_ (Eventually.of_forall fun m _ => ?_) ?_ ?_ hg
    · haveI := H.prob
      exact ((H.nev.const_mul 2).add (integrable_const 1)).const_mul _
    · simp only [X]
      split_ifs with h
      · exact Er_meas H h.1 h.2 f
      · exact aestronglyMeasurable_const
    · filter_upwards [edge, FH.I1.Se_dom (d := d) (J := J) (R := R₀) Rg.ν Rg.δ Rg.C, eventually_gt_atTop 0] with m h h' hm hd
      filter_upwards [hTz] with γ hγ
      simp only [X, if_pos (And.intro hm hd)]
      exact (h hd γ hγ).trans (mul_le_mul_of_nonneg_left (h' γ) W0)
    · filter_upwards [hTz, FH.I1.Se_zero (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N) (R := R₀) Rg.ν Rg.δ Rg.C] with γ hγ hz
      intro r hr
      have hz' : Tendsto (fun m : ℕ => Wt8 F f * Se Cs c.ν δ₀ R₀ (J/m) γ) atTop (𝓝 0) := by simpa using hz.const_mul (Wt8 F f)
      filter_upwards [edge, hz'.eventually (gt_mem_nhds hr), eventually_gt_atTop 0] with m h h' hm hd
      simp only [X, if_pos (And.intro hm hd)]
      exact (h hd γ hγ).trans_lt h'
  have dom := FH.I1.Se_dom (d := d) (J := J) (R := R₀) Rg.ν Rg.δ Rg.C
  filter_upwards [small, edge, dom, eventually_gt_atTop 0] with m hs he hdo hm hd
  let B : J86.Book d J (Lab' b ε P hor d J c R₀ N) := book F hF
  let V : Lab' b ε P hor d J c R₀ N → AVV d J → HB d J → ℂ := fun α => V8 (J := J) b ε P hor c R₀ N h₂ f m (B.center α).1 α.1
  refine ⟨_, ⟨V, fun α => V8_entry H Rg hF h8 hm hd f hc α, rfl⟩, ?_⟩
  obtain ⟨i1, e1⟩ := FH.I4.T4_int (b := b) (ε := ε) (P := P) (hor := hor) (J := J) (c := c) (R₀ := R₀) (N := N) (ρ := FH.W17.ro3 b ε hor d h₂) (τ := FH.W17.ve3 b ε hor d h₂)
    f o (fun e => ((0 : Fin 3),e)) m 8 fun s s' e e' k l => H.int f o m s s' e e' k l 8
  have iE : Integrable (Er b ε P hor c R₀ N h₂ f m) 𝓁 := by
    haveI := H.prob
    refine (((H.nev.const_mul 2).add (integrable_const 1)).const_mul (Wt8 F f)).mono' (Er_meas H hm hd f) ?_
    filter_upwards [hTz] with γ hγ
    exact (he hd γ hγ).trans (mul_le_mul_of_nonneg_left (hdo γ) W0)
  have ae : (fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l 8 γ) =ᵐ[𝓁]
      fun γ => ∑ α, avvValue (𝐐) f B α (V α) γ + Er b ε P hor c R₀ N h₂ f m γ := by
    filter_upwards [hTz] with γ hγ
    exact eight_eq Rg (fun_of H m) hm hd f o F hF γ hγ
  have iM : Integrable (fun γ => ∑ α, avvValue (𝐐) f B α (V α) γ) 𝓁 := by
    refine ((i1.congr ae).sub iE).congr (ae_of_all _ fun γ => ?_)
    simp
  have e3 : (∫ γ, (∑ α, avvValue (𝐐) f B α (V α) γ + Er b ε P hor c R₀ N h₂ f m γ) ∂𝓁) = (∫ γ, ∑ α, avvValue (𝐐) f B α (V α) γ ∂𝓁) + ∫ γ, Er b ε P hor c R₀ N h₂ f m γ ∂𝓁 :=
    integral_add iM iE
  rw [e1, reCLM_int i1, integral_congr_ae ae, e3, Complex.add_re]
  have e2 : (∫ γ, ∑' α, avvValue (𝐐) f B α (V α) γ ∂(𝐐).ℙ) = ∫ γ, ∑ α, avvValue (𝐐) f B α (V α) γ ∂𝓁 :=
    integral_congr_ae (ae_of_all _ fun γ => tsum_fintype _)
  have h1 := hs hd
  simp only [X, if_pos (And.intro hm hd)] at h1
  have h2 := (Complex.re_le_norm _).trans h1.le
  exact add_le_add (congrArg Complex.re e2).symm.le h2

/-! ### the actual model -/
section wire
open FH.V84KW

/-- **the regional form of item 8**; k = 1 -/
theorem reg8 {D : Local} (hD : D.Good) : RegionalH (D := D) (SAVV 8) fun _ _ => 1 := by
  intro K hK c hc A hA
  obtain ⟨R₁,-,H⟩ := FH.W19.prep hD c hc A hA
  refine ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk => ?_⟩
  have S := H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  exact item8_of S ⟨hD, he, S.mom, S.loc, h9, hc.n.1, hδ, hC⟩ F hF hl g o cs hk.2.2.2.1

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}
/-- **item 8 at the call sites** -/
theorem s8 (hD : D.Good) : NeedAt rk b cst hor (SAVV (D := D) 8) := FH.W19.s8_of hD (reg8 hD)
/-- **item 9 at the call sites** -/
theorem s9 (hD : D.Good) : NeedAt rk b cst hor (SAVV (D := D) 9) := FH.W19.s9_of hD (reg8 hD)

omit [FHGR.U.Item3] in
/-- the forms asked by `needH13_from` -/
theorem s8U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAVV 8) :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s8 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
omit [FHGR.U.Item3] in
theorem s9U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAVV 9) :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s9 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
omit [FHGR.U.Item3] in
/-- the form `At` used by `W19.full4` -/
theorem s8At (hor : Bool) : FH.R20.At hor (SAVV 8) := fun I D hD cst => letI := I; s8 hD
end wire
end FH.I6
#print axioms FH.I6.item8_of
#print axioms FH.I6.reg8
#print axioms FH.I6.s8U
#print axioms FH.I6.s8At
#print axioms FH.I6.s9U
