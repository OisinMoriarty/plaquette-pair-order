/-
V84K_Bare. Sums over the ordinary events of a history, written with the bins of
the grid and the density times of (H19), (H22).
* `cn w S`   number of the events with time in S, with weight w;
* `bz`       the bin sum of one bond and one unit cell, `bz_eq` its value as a sum over events;
* `bz_lim`   at almost every history it tends to the sum of w Rmid^2 over the events (`evz`);
* `Vc_le`    the density of a row is bounded, uniformly in time and history (retained histories);
* `bz_int`   integrability of `evz` and convergence of the means (dominated convergence).
`bare_evz`, `square_evz`: `Events.bare` and `Events.square` of `events` are `evz` for w = u^2, onLink.
-/
import FH.K9_Clamp
import FH.K9_Coef
import FH.V84K_Items
import FH.K8_Item10
import FH.W17_Use

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KB
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86Q FH.C86Q.TT FH.V84S FH.K9
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.V84K (LDom Tz events)
open FH.Q84.Need (cutO cutV)
open FH.W13.Phys (nE)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

/-- weighted number of events in S -/
def cn (w : Ac d → ℝ) (S : Set ℝ) (γ : HB d J) : ℝ := ∑ i, if γ.1.2 i ∈ S then w (γ.1.1.2.2 i) else 0

theorem cn_meas (w : Ac d → ℝ) {S : Set ℝ} (hS : MeasurableSet S) : Measurable (cn (J := J) w S) := by
  have h : Measurable fun ω : Hs d => ∑ i, if ω.2 i ∈ S then w (ω.1.2.2 i) else 0 := by
    refine FH.PD.hs_meas fun c => ?_
    change Measurable fun u : Fin c.1 → ℝ => ∑ j : Fin c.1, if u j ∈ S then w (c.2.2 j) else 0
    exact Finset.measurable_sum _ fun j _ => Measurable.ite ((measurable_pi_apply j) hS) measurable_const measurable_const
  exact h.comp measurable_subtype_coe

/-- the unit cell of an index -/
def cel (k : Fin J) : Set ℝ := Set.Ioc (k:ℝ) (k+1)

variable (b ε P hor c R₀ N) in
/-- the row at the density time of a bin, minus the offset -/
def rr (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (cc : ℝ) (e : Link d) (s : Bool) (k : ℕ) (γ : HB d J) : ℂ :=
  Vc b ε P hor c R₀ N (f e) (V84S.pt J m cc s k) (pt_mem (Jpos J) _ _ _ _) γ - o e

variable (b ε P hor c R₀ N) in
def bz (w : Ac d → ℝ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (cc cc' : ℝ) (z : Link d × Fin J) (γ : HB d J) : ℂ :=
  ∑ k : Fin (m^2), (cn w (bin J (m^2) k ∩ cel z.2) γ : ℂ) *
    avB fun s s' => rr b ε P hor c R₀ N f o m cc z.1 s k γ * rr b ε P hor c R₀ N f o m cc' z.1 s' k γ

theorem bin_one {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 < t ∧ t < J) (G : ℕ → ℂ) :
    ∑ k : Fin M, (if t ∈ bin J M k then G k else 0) = G (ix J M t) := by
  have l := ix_lt (Jpos J) hM (x := t) ⟨ht.1, ht.2.le⟩
  rw [Finset.sum_eq_single ⟨ix J M t, l⟩]
  · rw [if_pos]; exact ⟨⟨ht.1, ht.2.le⟩, rfl⟩
  · intro k _ hk
    rw [if_neg]
    rintro ⟨-, h⟩
    exact hk (Fin.ext h.symm)
  · simp

theorem bz_eq (w : Ac d → ℝ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {m : ℕ} (hm : 0 < m) (cc cc' : ℝ) (z : Link d × Fin J) (γ : HB d J) :
    bz b ε P hor c R₀ N w f o m cc cc' z γ = ∑ i, if γ.1.2 i ∈ cel z.2 then (w (γ.1.1.2.2 i) : ℂ) *
      avB (fun s s' => rr b ε P hor c R₀ N f o m cc z.1 s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m cc' z.1 s' (ix J (m^2) (γ.1.2 i)) γ) else 0 := by
  unfold bz cn
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bin_one (J := J) (pow_pos hm 2) (γ.2.tm i) (fun k => if γ.1.2 i ∈ cel z.2 then (w (γ.1.1.2.2 i) : ℂ) *
      avB (fun s s' => rr b ε P hor c R₀ N f o m cc z.1 s k γ * rr b ε P hor c R₀ N f o m cc' z.1 s' k γ) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : γ.1.2 i ∈ bin J (m^2) k <;> by_cases h2 : γ.1.2 i ∈ cel z.2 <;> simp [h1, h2]

theorem avB_le {g : Bool → Bool → ℂ} {K : ℝ} (h : ∀ s s', ‖g s s'‖ ≤ K) : ‖avB g‖ ≤ K := by
  unfold avB
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ s ∈ (Finset.univ : Finset Bool), ‖∑ s', g s s'‖ ≤ 2 * K := fun s _ => by
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_bool]; linarith [h s true, h s false]
  refine (Finset.sum_le_sum this).trans ?_
  rw [Fintype.sum_bool]; linarith

theorem bz_le {w : Ac d → ℝ} {W H : ℝ} (W0 : 0 ≤ W) (hw : ∀ a, |w a| ≤ W) (hH : 0 ≤ H) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (cc cc' : ℝ) (z : Link d × Fin J) {γ : HB d J}
    (hr : ∀ m cc e s k, ‖rr b ε P hor c R₀ N f o m cc e s k γ‖ ≤ H) :
    ‖bz b ε P hor c R₀ N w f o m cc cc' z γ‖ ≤ W * H^2 * (1 + nE γ.1) := by
  have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold bz
    haveI : IsEmpty (Fin (0^2)) := by simpa using Fin.isEmpty
    rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]; positivity
  rw [bz_eq w f o hm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (W * H^2) fun i _ => ?_).trans ?_)
  · split_ifs
    · rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hw _) (avB_le fun s s' => ?_) (norm_nonneg _) W0
      rw [norm_mul, pow_two H]; exact mul_le_mul (hr _ _ _ _ _) (hr _ _ _ _ _) (norm_nonneg _) hH
    · rw [norm_zero]; positivity
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by change (nE γ.1 : ℝ) ≤ _; linarith) (by positivity)

theorem bz_meas {μ : Measure (HB d J)} (w : Ac d → ℝ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (cc cc' : ℝ) (z : Link d × Fin J)
    (hr : ∀ m cc e s k, AEStronglyMeasurable (rr b ε P hor c R₀ N f o m cc e s k) μ) :
    AEStronglyMeasurable (bz b ε P hor c R₀ N w f o m cc cc' z) μ := by
  unfold bz avB
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  refine AEStronglyMeasurable.mul (Complex.measurable_ofReal.comp (cn_meas w ((bin_meas _ _ k).inter measurableSet_Ioc))).aestronglyMeasurable ?_
  simp only [div_eq_mul_inv]
  exact (Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => (hr _ _ _ _ _).mul (hr _ _ _ _ _)).mul_const _

/-! ### the bound of a row -/
theorem row_const {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) (hD : D.Good) (h₂ : 2 ≤ d)
    {E T' : Type} [Fintype E] [Fintype T'] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (f : HI.Site d → ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J), ∀ γ ∈ Tz d J, ‖Vc b ε P hor c R₀ N f u hu γ‖ ≤ G := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  let p : Fin 4 → C86Z.Coord Bool (Pl d) (Fin (1^2) × E) → ℂ := fun _ => V84Z.row f false
  obtain ⟨C, C0, hC⟩ := probes_bound p ((List.finRange 4).filter (· ∈ ({1} : Finset (Fin 4))))
  let S : ℝ := ∑ a : Lab' b ε P hor d J c R₀ N, F a.1
  have S0 : 0 ≤ S := Finset.sum_nonneg fun a _ => hF a.1
  refine ⟨∑ t, ∑ x, ‖p 1 (.inl (t,x))‖ * 6 + C * S, by positivity, fun u hu γ hγ => ?_⟩
  have rv := read_Vc (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) hD h₂ (ρ := cutO d ρ (bin J (1^2))) (τ := cutV b ε hor d τ (bin J (1^2)))
    (u := fun _ : Bool => u) (fun _ => hu) false f 1 p rfl γ
  rw [← rv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold V84Z.rd
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (dens_le _ _ γ t x) (norm_nonneg _)
  · refine (hC _ _).trans (mul_le_mul_of_nonneg_left ?_ C0)
    have card : (Fintype.card Bool : ℝ) ≤ 8 := by simp; norm_num
    unfold Jet.mass
    calc _ ≤ ∑ v, ∑ a : Lab' b ε P hor d J c R₀ N, ‖cf b ε P hor c R₀ N ρ τ 1 (fun _ : Bool => u) (fun _ => hu) a.1 γ v‖ :=
          Finset.sum_le_sum fun v _ => by rw [FH.K9.on_lab]; exact norm_sum_le _ _
      _ = ∑ a : Lab' b ε P hor d J c R₀ N, ∑ v, ‖cf b ε P hor c R₀ N ρ τ 1 (fun _ : Bool => u) (fun _ => hu) a.1 γ v‖ := Finset.sum_comm
      _ ≤ S := Finset.sum_le_sum fun a _ => h8.dom _ _ _ (cut_pr hp card 1 _ fun _ => hu) a.1 γ hγ ∅

/-- one constant for all bonds, times, signs, bins -/
theorem rr_const {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) (hD : D.Good) (h₂ : 2 ≤ d)
    {E T' : Type} [Fintype E] [Fintype T'] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) (e : Link d), ∀ γ ∈ Tz d J, ‖Vc b ε P hor c R₀ N (f e) u hu γ - o e‖ ≤ H := by
  choose G G0 hG using fun e => row_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp (f e)
  refine ⟨∑ e, (G e + |o e|), Finset.sum_nonneg fun e _ => add_nonneg (G0 e) (abs_nonneg _), fun u hu e γ hγ => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun e => G e + |o e|) (fun e _ => add_nonneg (G0 e) (abs_nonneg _)) (Finset.mem_univ e))
  refine (norm_sub_le _ _).trans (add_le_add (hG e u hu γ hγ) ?_)
  rw [Complex.norm_real]; rfl

theorem Vc_meas (hD : D.Good) (h₂ : 2 ≤ d) {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (hT : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84KF.TameT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ)
    (f : HI.Site d → ℝ) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) :
    AEStronglyMeasurable (Vc b ε P hor c R₀ N f u hu) (Interface.law b ε P hor d J c R₀ N) := by
  obtain ⟨k, s, hs, e⟩ := cell_of (J := J) hu
  have m : AEStronglyMeasurable (fun γ => (∑ x, f x * (FH.C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s : ℝ)) (Interface.law b ε P hor d J c R₀ N) :=
    Finset.aestronglyMeasurable_fun_sum _ fun x _ => (FH.V84KF.B_measT hD h₂ hT k s x hs.1 hs.2).const_mul _
  refine (Complex.continuous_ofReal.comp_aestronglyMeasurable m).congr (ae_of_all _ fun γ => ?_)
  exact (Vc_cell hD h₂ k hs f hu e γ).symm

/-! ### the limit at one history -/
section lim
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂
variable (P J c R₀ N) in
/-- the weighted squares at the events of one bond and one cell -/
def evz (w : Ac d → ℝ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (z : Link d × Fin J) (γ : HB d J) : ℝ :=
  ∑ i, if γ.1.2 i ∈ cel z.2 then w (γ.1.1.2.2 i) * HR.Rmid 𝐐 f o z.1 z.2 (γ.1.2 i - (z.2:ℕ)) γ ^ 2 else 0

/-- the events of `V84K.events`, any function of the time and the action -/
theorem ev_sum (g : ℝ → ℝ → ℝ) (h0 : ∀ t, g 0 t = 0) (z : Link d × Fin J) (γ : HB d J) :
    ∑ n ∈ (events P J c R₀ N q h₂).labels z γ, g ((events P J c R₀ N q h₂).u z γ n) ((events P J c R₀ N q h₂).time z γ n) =
      ∑ i, if γ.1.2 i ∈ cel z.2 then g (q.u (γ.1.1.2.2 i) z.1) (γ.1.2 i - (z.2:ℕ)) else 0 := by
  unfold events
  dsimp only
  rw [Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (Fin.valEmbedding i : ℕ) < γ.1.1.1 := i.isLt
  simp only [dif_pos e1]
  change (if _ then g (q.u (γ.1.1.2.2 i) z.1) (γ.1.2 i - (z.2:ℕ)) else 0) = _
  by_cases h : onLink z.1 (γ.1.1.2.2 i) = 0
  · have : q.u (γ.1.1.2.2 i) z.1 = 0 := by
      have := q.u_le (γ.1.1.2.2 i) z.1
      rw [h, mul_zero] at this
      exact abs_nonpos_iff.1 this
    simp [h, this, h0]
  · simp [h, cel, Set.mem_Ioc]

theorem bare_evz (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (z : Link d × Fin J) (γ : HB d J) :
    J86S.Events.bare (events P J c R₀ N q h₂) f o z γ = evz P J c R₀ N q h₂ (fun a => q.u a z.1 ^ 2) f o z γ :=
  ev_sum q h₂ (fun u t => u^2 * HR.Rmid 𝐐 f o z.1 z.2 t γ ^ 2) (fun t => by simp) z γ

theorem square_evz (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (z : Link d × Fin J) (γ : HB d J) :
    J86S.Events.square (events P J c R₀ N q h₂) f o z γ = evz P J c R₀ N q h₂ (onLink z.1) f o z γ := by
  unfold J86S.Events.square events evz
  dsimp only
  rw [Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (Fin.valEmbedding i : ℕ) < γ.1.1.1 := i.isLt
  simp only [dif_pos e1]
  change (if _ then HR.Rmid 𝐐 f o z.1 z.2 (γ.1.2 i - (z.2:ℕ)) γ ^ 2 else 0) = _
  have o1 : onLink z.1 (γ.1.1.2.2 i) = 0 ∨ onLink z.1 (γ.1.1.2.2 i) = 1 := by
    unfold onLink; split <;> [split <;> simp; simp]
  rcases o1 with h | h <;> simp [h, cel, Set.mem_Ioc]

variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC

theorem bz_lim (w : Ac d → ℝ) {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (hl : Lefts q h₂ P J c R₀ N γ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    {cc cc' : ℝ} (hc : 0 < cc) (hc' : 0 < cc') (z : Link d × Fin J) :
    Tendsto (fun m : ℕ => bz b ε P hor c R₀ N w f o m cc cc' z γ) atTop (𝓝 (evz P J c R₀ N q h₂ w f o z γ : ℂ)) := by
  have key : Tendsto (fun m : ℕ => ∑ i, if γ.1.2 i ∈ cel z.2 then (w (γ.1.1.2.2 i) : ℂ) *
      avB (fun s s' => rr b ε P hor c R₀ N f o m cc z.1 s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m cc' z.1 s' (ix J (m^2) (γ.1.2 i)) γ) else 0)
      atTop (𝓝 (evz P J c R₀ N q h₂ w f o z γ : ℂ)) := by
    unfold evz
    rw [Complex.ofReal_sum]
    refine tendsto_finset_sum _ fun i _ => ?_
    by_cases hi : γ.1.2 i ∈ cel z.2
    · simp only [if_pos hi]
      have s0 : 0 < γ.1.2 i - (z.2:ℕ) := by linarith [hi.1]
      have s1 : γ.1.2 i - (z.2:ℕ) < 1 := by
        have := lt_of_le_of_ne hi.2 (by have := hγ.2.1 i ((z.2:ℕ)+1); push_cast at this; exact this)
        linarith
      have L := av_lim q h₂ hD h hm hloc h9 hν hδ hC hγ hl f o z.1 z.1 z.2 z.2 s0 s1 s0 s1 hc hc'
      rw [Complex.ofReal_mul, pow_two (HR.Rmid _ _ _ _ _ _ _)]
      refine Tendsto.const_mul _ ?_
      have e : ((z.2:ℕ):ℝ) + (γ.1.2 i - (z.2:ℕ)) = γ.1.2 i := by ring
      simp only [e] at L
      exact L
    · simp only [if_neg hi, Complex.ofReal_zero]; exact tendsto_const_nhds
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (bz_eq w f o hm cc cc' z γ).symm

/-- **dominated convergence**: the squares at the events are integrable, the means of the bin sums converge -/
theorem bz_int {E T' : Type} [Fintype E] [Fintype T'] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {r : Readout J T'}
    (hp : Interface.Probes b ε hor d J r ρ τ 8)
    (hT : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84KF.TameT b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hI : Integrable (fun γ : HB d J => (1 + nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N))
    {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {w : Ac d → ℝ} {W : ℝ} (hw : ∀ a, |w a| ≤ W) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    {cc cc' : ℝ} (hc : 0 < cc) (hc' : 0 < cc') (z : Link d × Fin J) :
    (∀ m, Integrable (bz b ε P hor c R₀ N w f o m cc cc' z) (Interface.law b ε P hor d J c R₀ N)) ∧
    Integrable (evz P J c R₀ N q h₂ w f o z) (Interface.law b ε P hor d J c R₀ N) ∧
    Tendsto (fun m : ℕ => ∫ γ, bz b ε P hor c R₀ N w f o m cc cc' z γ ∂Interface.law b ε P hor d J c R₀ N) atTop
      (𝓝 ((∫ γ, evz P J c R₀ N q h₂ w f o z γ ∂Interface.law b ε P hor d J c R₀ N : ℝ) : ℂ)) := by
  obtain ⟨H, H0, hH⟩ := rr_const (P := P) (c := c) (R₀ := R₀) (N := N) hF h8 hD h₂ hp f o
  have W0 : 0 ≤ |W| := abs_nonneg _
  have hw' (a) : |w a| ≤ |W| := (hw a).trans (le_abs_self _)
  have rm (m cc e s k) : AEStronglyMeasurable (rr b ε P hor c R₀ N f o m cc e s k) (Interface.law b ε P hor d J c R₀ N) :=
    (Vc_meas hD h₂ (hT 1) (f e) _ (pt_mem (Jpos J) _ _ _ _)).sub aestronglyMeasurable_const
  have bm (m) := bz_meas (μ := Interface.law b ε P hor d J c R₀ N) w f o m cc cc' z rm
  have dom := hI.const_mul (|W| * H^2)
  have bd (m) : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, ‖bz b ε P hor c R₀ N w f o m cc cc' z γ‖ ≤ |W| * H^2 * (1 + nE γ.1) := by
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact bz_le W0 hw' H0 f o m cc cc' z fun m cc e s k => hH _ _ e γ hγ
  have lim : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, Tendsto (fun m : ℕ => bz b ε P hor c R₀ N w f o m cc cc' z γ) atTop
      (𝓝 (evz P J c R₀ N q h₂ w f o z γ : ℂ)) := by
    filter_upwards [goods_ae h₂ hD h hm, lefts_ae q h₂ hD h hm hloc h9 hν hδ hC] with γ g l
    exact bz_lim q h₂ hD h hm hloc h9 hν hδ hC w g l f o hc hc' z
  have em : AEStronglyMeasurable (fun γ => (evz P J c R₀ N q h₂ w f o z γ : ℂ)) (Interface.law b ε P hor d J c R₀ N) :=
    aestronglyMeasurable_of_tendsto_ae atTop bm lim
  have ei : Integrable (fun γ => (evz P J c R₀ N q h₂ w f o z γ : ℂ)) (Interface.law b ε P hor d J c R₀ N) := by
    refine dom.mono' em ?_
    filter_upwards [lim, ae_all_iff.2 bd] with γ l b'
    exact le_of_tendsto l.norm (Eventually.of_forall b')
  refine ⟨fun m => dom.mono' (bm m) (bd m), ?_, ?_⟩
  · simpa using ei.re
  · have := tendsto_integral_of_dominated_convergence _ bm dom bd lim
    rwa [integral_complex_ofReal] at this
end lim
end FH.V84KB
#print axioms FH.V84KB.bz_int
#print axioms FH.V84KB.bare_evz
#print axioms FH.V84KB.square_evz
