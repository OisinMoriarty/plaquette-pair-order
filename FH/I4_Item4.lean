/-
I4_Item4. `V84K.Item4`: the term AA u{1,3} of (H22), term 5 of H.13. For J ∣ m, m ≥ J the term
T4 m 4 EQUALS `E.item5Value` of explicit `XX` (the ordinary events, with weight u² ≤ 4 per event) and
`YY` (the second derivatives of the potential in two event slots); no error γ is used.
Costs: 1 ≤ cs.density, 1 ≤ cs.current.
-/
import FH.I4_Wire5
import FH.J86E_Slots

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I4
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K
open FH.Q84.Need (cutO cutV)
open FH.J86.E (Packet Sample AACorr touches Included nearby)

/-! ### averages of samples over the four signs -/
theorem packet_av {ok : ℂ → Prop} {κ : Type} [Fintype κ] (S : κ → Prop) [DecidablePred S] (W : κ → ℂ) (v : Bool → Bool → κ → ℂ)
    (h : ∀ s s' r, S r → ok (v s s' r)) :
    Packet ok (∑ r, if S r then ‖W r‖ else 0) (avB fun s s' => ∑ r, if S r then W r * v s s' r else 0) := by
  have k := Packet.finite (ok := ok) (𝕜 := ℂ) (ι := (Bool × Bool) × κ) (Finset.univ ×ˢ Finset.univ.filter S) (fun t => W t.2 / 4)
    (fun t => v t.1.1 t.1.2 t.2) fun t ht => h _ _ _ (Finset.mem_filter.1 (Finset.mem_product.1 ht).2).2
  convert k using 1
  · rw [Finset.sum_product]
    simp only [norm_div, Finset.sum_const, Finset.sum_filter]
    simp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  · rw [Finset.sum_product, Fintype.sum_prod_type]
    unfold avB
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · simp only [smul_eq_mul]; ring
    · simp

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

variable (b ε P hor c R₀ N ρ τ) in
/-- the second density block, both rows contracted -/
def dv (f : Link d → HI.Site d → ℝ) (m : ℕ) (s s' : Bool) (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) : ℂ :=
  ∑' α : Lab' b ε P hor d J c R₀ N, J86.E.pair f e e' (KK b ε P hor c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l))
    (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 1 3 false true γ α)

variable (b ε P hor c R₀ N ρ τ) in
/-- the coefficient of two events of one function; the density time is irrelevant -/
def ee (a : Link d → E) (m : ℕ) (α : (Interface.scalN b ε P hor d J c R₀ N).ι) (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) : ℂ :=
  cj b ε P hor c R₀ N ρ τ m (fun _ : Unit => (0:ℝ)) (fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩) γ α (tw 0 2 (.inr (k,a e)) (.inr (l,a e')))

variable (ρ) in
/-- the slope of the i-th event in the slot (k,e) -/
def dd (a : Link d → E) (m : ℕ) (e : Link d) (k : Fin (m^2)) (γ : HB d J) (i : Fin γ.1.1.1) : ℂ :=
  V84Z.slope d J (cutO d ρ (bin J (m^2))) γ i (k,a e)
variable (ρ) in
/-- the bare weight of a bin -/
def ww4 (a : Link d → E) (m : ℕ) (e : Link d) (k : Fin (m^2)) (γ : HB d J) : ℂ := -∑ i, dd ρ a m e k γ i * dd ρ a m e k γ i

variable (b ε P hor c R₀ N ρ τ) in
def XX (f : Link d → HI.Site d → ℝ) (a : Link d → E) (m : ℕ) (K : Fin J) (e : Link d) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ k, if cel J m k = K then ww4 ρ a m e k γ * dv b ε P hor c R₀ N ρ τ f m s s' e e k k γ else 0
variable (b ε P hor c R₀ N ρ τ) in
def YY (f : Link d → HI.Site d → ℝ) (a : Link d → E) (m : ℕ) (α : Lab' b ε P hor d J c R₀ N) (K L : Fin J) (e e' : Link d) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ r : Fin (m^2) × Fin (m^2), if cel J m r.1 = K ∧ cel J m r.2 = L then
    ee b ε P hor c R₀ N ρ τ a m α.1 e e' r.1 r.2 γ * dv b ε P hor c R₀ N ρ τ f m s s' e e' r.1 r.2 γ else 0

theorem sl_test {M : ℕ} (k : Fin M) (i : E) (g : Fin M × E → ℂ) : V84Z.sl (ptest (d := d) k i) g = g (k,i) := by
  unfold V84Z.sl; simp [ptest]

theorem i4_four [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 4 γ =
      (-∑ i, dd ρ a m e k γ i * dd ρ a m e' l γ i) * dv b ε P hor c R₀ N ρ τ f m s s' e e' k l γ +
        ∑ α : Lab' b ε P hor d J c R₀ N, ee b ε P hor c R₀ N ρ τ a m α.1 e e' k l γ * dv b ε P hor c R₀ N ρ τ f m s s' e e' k l γ := by
  set Φ := (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).on Finset.univ γ ∅ with hΦ
  have h1 : V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {0,2} = ∑ α : Lab' b ε P hor d J c R₀ N, ee b ε P hor c R₀ N ρ τ a m α.1 e e' k l γ := by
    rw [Sw.blk_two _ (by decide)]
    change ∑ z, ptest k (a e) z * ∑ z1, ptest l (a e') z1 * _ = _
    rw [test_sum, test_sum]
    refine (FH.K8.on_lab _ _ _ γ _).trans (Finset.sum_congr rfl fun α _ => ?_)
    let v : Slot (C86Z.Coord Empty (Pl d) (Fin (m^2) × E)) := tw 0 2 (.inr (k,a e)) (.inr (l,a e'))
    have r1 := cj_ren (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) m (fun t : Empty => t.elim) (fun t => t.elim)
      (u4 J m s s' k l) (u4_mem J m s s' k l) (fun t => t.elim) (fun t => t.elim) γ α.1 v
    have r2 := cj_ren (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) m (fun t : Empty => t.elim) (fun t => t.elim)
      (fun _ : Unit => (0:ℝ)) (fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩) (fun t => t.elim) (fun t => t.elim) γ α.1 v
    rw [tw_ren] at r1 r2
    exact r1.trans r2.symm
  have h2 : V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {1,3} = dv b ε P hor c R₀ N ρ τ f m s s' e e' k l γ :=
    blk_sum _ _ _ γ (by decide) false true _ (f e) (f e') rfl rfl
  change (-∑ i, V84Z.sl (ptest k (a e)) _ * V84Z.sl (ptest l (a e')) _ + V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {0,2}) *
    V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) Φ {1,3} = _
  rw [h1, h2, add_mul, Finset.sum_mul]
  simp only [sl_test]
  rfl

/-! ### the ordinary events -/
section bare
variable {q : Couplings b ε hor d} {a : Link d → E} (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
include ao

theorem dd_le (m : ℕ) (e : Link d) (k : Fin (m^2)) (γ : HB d J) (i) :
    ‖dd ρ a m e k γ i‖ ≤ if γ.1.2 i ∈ bin J (m^2) k then 2 * onLink e (γ.1.1.2.2 i) else 0 := by
  unfold dd V84Z.slope
  generalize γ.1.1.2.2 i = x
  have n0 (x : Ac d) := onLink_nn e x
  cases x with
  | inr x =>
    change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]
    split_ifs <;> [exact mul_nonneg zero_le_two (n0 _); exact le_rfl]
  | inl x =>
    unfold cutO
    dsimp only
    split_ifs
    · rw [ao, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact q.u_le _ _
    · simp

/-- one event, one bin, one bond -/
theorem dd_off (m : ℕ) {e e' : Link d} {k l : Fin (m^2)} (h : ¬ (e = e' ∧ k = l)) (γ : HB d J) (i) :
    dd ρ a m e k γ i * dd ρ a m e' l γ i = 0 := by
  by_contra hne
  have h1 := dd_le (J := J) ao m e k γ i
  have h2 := dd_le (J := J) ao m e' l γ i
  have n1 := norm_pos_iff.2 (left_ne_zero_of_mul hne)
  have n2 := norm_pos_iff.2 (right_ne_zero_of_mul hne)
  split_ifs at h1 with b1
  swap
  · linarith
  split_ifs at h2 with b2
  swap
  · linarith
  refine h ⟨?_, ?_⟩
  · by_contra he
    have s := onLink_sum (γ.1.1.2.2 i)
    have := Finset.add_le_sum (f := fun j => onLink j (γ.1.1.2.2 i)) (s := Finset.univ) (fun j _ => onLink_nn j _) (Finset.mem_univ e) (Finset.mem_univ e') he
    beta_reduce at this
    have v (j : Link d) : onLink j (γ.1.1.2.2 i) = 0 ∨ onLink j (γ.1.1.2.2 i) = 1 := by
      unfold onLink; split
      · split_ifs <;> simp
      · simp
    rcases v e with h | h <;> rcases v e' with h' | h' <;> rw [h] at h1 this <;> rw [h'] at h2 this <;> linarith
  · by_contra hk
    exact Set.disjoint_left.1 ((bins (J := J) (m^2)).disj k l hk) b1 b2

/-- **the bare weights of a cell**: at most 4 per event of the bond -/
theorem ww4_sum (m : ℕ) (hd : J ∣ m) (h₂ : 2 ≤ d) (K : Fin J) (e : Link d) (γ : HB d J) :
    ∑ k, (if cel J m k = K then ‖ww4 ρ a m e k γ‖ else 0) ≤ 4 * J86.E.count (path b ε P hor d J c R₀ N q h₂) e K γ := by
  have cnt : J86.E.count (path b ε P hor d J c R₀ N q h₂) e K γ = evs (onLink e) K 0 1 γ.1 := evs_inc (onLink e) K le_rfl zero_le_one γ.1
  rw [cnt]
  unfold evs
  rw [Finset.mul_sum]
  have h1 (k) : (if cel J m k = K then ‖ww4 ρ a m e k γ‖ else 0) ≤
      ∑ i, if cel J m k = K ∧ γ.1.2 i ∈ bin J (m^2) k then 4 * onLink e (γ.1.1.2.2 i) else 0 := by
    split_ifs with hk
    · unfold ww4
      rw [norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have := dd_le (J := J) ao m e k γ i
      have n0 := onLink_nn e (γ.1.1.2.2 i)
      have n1 := (Finset.single_le_sum (f := fun j => onLink j (γ.1.1.2.2 i)) (fun j _ => onLink_nn j _) (Finset.mem_univ e)).trans (onLink_sum _)
      rw [norm_mul]
      simp only [hk, true_and]
      split_ifs at this ⊢
      · nlinarith [norm_nonneg (dd ρ a m e k γ i)]
      · have : ‖dd ρ a m e k γ i‖ = 0 := le_antisymm this (norm_nonneg _)
        rw [this]; simp
    · exact Finset.sum_nonneg fun i _ => by rw [if_neg fun h => hk h.1]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have n0 := onLink_nn e (γ.1.1.2.2 i)
  by_cases hx : ∃ k, cel J m k = K ∧ γ.1.2 i ∈ bin J (m^2) k
  · obtain ⟨k, hk, hb⟩ := hx
    rw [Finset.sum_eq_single k (fun l _ hl => if_neg fun h => Set.disjoint_left.1 ((bins (J := J) (m^2)).disj l k hl) h.2 hb) (by simp),
      if_pos ⟨hk,hb⟩]
    have t := bin_cel hd k hb
    rw [hk] at t
    rw [if_pos ⟨by linarith [t.1], t.2⟩]
  · push_neg at hx
    rw [Finset.sum_eq_zero fun k _ => if_neg fun h => hx k h.1 h.2]
    split_ifs <;> positivity
end bare

/-- the identity at every history -/
theorem four_eq [Fintype (Lab' b ε P hor d J c R₀ N)] {q : Couplings b ε hor d} {a : Link d → E}
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ)) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (γ : HB d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 4 γ) =
      ∑ K, ∑ e, XX b ε P hor c R₀ N ρ τ f a m K e γ + ∑ K, ∑ L, ∑ e, ∑ e', ∑ α, YY b ε P hor c R₀ N ρ τ f a m α K L e e' γ := by
  have hX : ∑ K, ∑ e, XX b ε P hor c R₀ N ρ τ f a m K e γ = avB fun s s' => ∑ e, ∑ k, ww4 ρ a m e k γ * dv b ε P hor c R₀ N ρ τ f m s s' e e k k γ := by
    unfold XX
    simp only [← avB_sum]
    congr 1; funext s s'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq]; simp
  have hY : ∑ K, ∑ L, ∑ e, ∑ e', ∑ α, YY b ε P hor c R₀ N ρ τ f a m α K L e e' γ = avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, ∑ α : Lab' b ε P hor d J c R₀ N,
      ee b ε P hor c R₀ N ρ τ a m α.1 e e' k l γ * dv b ε P hor c R₀ N ρ τ f m s s' e e' k l γ := by
    unfold YY
    simp only [← avB_sum]
    congr 1; funext s s'
    let g (e e' : Link d) (α : Lab' b ε P hor d J c R₀ N) (r : Fin (m^2) × Fin (m^2)) :=
      ee b ε P hor c R₀ N ρ τ a m α.1 e e' r.1 r.2 γ * dv b ε P hor c R₀ N ρ τ f m s s' e e' r.1 r.2 γ
    change ∑ K, ∑ L, ∑ e, ∑ e', ∑ α, ∑ r, (if cel J m r.1 = K ∧ cel J m r.2 = L then g e e' α r else 0) = _
    have s1 (K : Fin J) : ∑ L, ∑ e, ∑ e', ∑ α, ∑ r, (if cel J m r.1 = K ∧ cel J m r.2 = L then g e e' α r else 0) =
        ∑ e, ∑ e', ∑ α, ∑ r, if cel J m r.1 = K then g e e' α r else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : cel J m r.1 = K <;> simp [h]
    simp only [s1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ => ?_
    rw [← Fintype.sum_prod_type' (f := fun k l => ∑ α : Lab' b ε P hor d J c R₀ N, g e e' α (k,l)), Finset.sum_comm (s := Finset.univ (α := Fin (m^2) × Fin (m^2))),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    simp
  rw [hX, hY]
  have av_add (g h : Bool → Bool → ℂ) : avB g + avB h = avB fun s s' => g s s' + h s s' := by
    unfold avB; simp only [Fintype.sum_bool]; ring
  rw [av_add]
  congr 1; funext s s'
  simp only [i4_four, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single e (fun e' _ he => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
    rw [Finset.sum_eq_zero fun i _ => dd_off ao m (fun h => he h.1.symm) γ i]; simp) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by
    rw [Finset.sum_eq_zero fun i _ => dd_off ao m (fun h => hl h.2.symm) γ i]; simp) (by simp)]
  rfl

section adm
variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
  {T' : Type} [Fintype T'] {r₀ : Readout J T'} (hp : Interface.Probes b ε hor d J r₀ ρ τ 8)
include h8 hp

theorem dv_sample (hl : DenLoc b ε P hor d J c R₀ N) {m : ℕ}
    (hz : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))) (hJm : J ≤ m) {A : ℝ} (hA : 1 ≤ A) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (f : Link d → HI.Site d → ℝ) (s s' : Bool) (e e' : Link d) (k l : Fin (m^2)) :
    Sample (book F hF) f A (nearby J) (cel J m k) (cel J m l) e e' (dv b ε P hor c R₀ N ρ τ f m s s' e e' k l γ) := by
  obtain ⟨t1,i1,a1,b1⟩ := pt_cel (J := J) hJm s k
  obtain ⟨t2,i2,a2,b2⟩ := pt_cel (J := J) hJm s' l
  have um := u4_mem J m s s' k l
  exact ⟨t1, t2, _, i1, i2, fun α => kk_vv hF hγ (fun α => h8.dom _ _ _ (cut8 hp (by simp; norm_num) m _ um) α γ hγ ∅) hl (hz _ um)
    (by decide) (t := false) (t' := true) a1 b1 a2 b2 hA α, rfl⟩

theorem yy_corr (hl : DenLoc b ε P hor d J c R₀ N) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) {a : Link d → E} (hn : NearAll J ρ τ a) {m : ℕ}
    (hz : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))) (hm : 0 < m) (hJm : J ≤ m) (hd : J ∣ m) {A C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (f : Link d → HI.Site d → ℝ) (α : Lab' b ε P hor d J c R₀ N) (K L : Fin J) (e e' : Link d) :
    AACorr (book F hF) C α (book F hF) f A (nearby J) K L e e' (YY b ε P hor c R₀ N ρ τ f a m α K L e e' γ) := by
  refine ⟨_, packet_av (fun r : Fin (m^2) × Fin (m^2) => cel J m r.1 = K ∧ cel J m r.2 = L) _ _ ?_, ?_, fun hpos => ?_⟩
  · rintro s s' r ⟨h1, h2⟩
    have := dv_sample hF h8 hp hl hz hJm hA hγ f s s' e e' r.1 r.2
    rwa [h1, h2] at this
  · rw [← Finset.sum_filter]
    have inj : Set.InjOn (fun r : Fin (m^2) × Fin (m^2) => (tw 0 2 (.inr (r.1,a e)) (.inr (r.2,a e')) : Slot (C86Z.Coord Unit (Pl d) (Fin (m^2) × E))))
        ((Finset.univ.filter fun r : Fin (m^2) × Fin (m^2) => cel J m r.1 = K ∧ cel J m r.2 = L) : Set _) := by
      intro r _ r' _ h
      have h1 := congrFun h 0
      have h2 := congrFun h 2
      dsimp only at h1 h2
      rw [tw_i (by decide), tw_i (by decide)] at h1
      rw [tw_j, tw_j] at h2
      simp at h1 h2
      exact Prod.ext h1 h2
    obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = cj b ε P hor c R₀ N ρ τ m (fun _ : Unit => (0:ℝ)) (fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩) γ α.1 := ⟨_, rfl⟩
    have hM : Φ.mass ≤ F α.1 := by rw [hΦ]; exact cj_mass h8 hp (by simp) m _ _ hγ α.1
    refine le_trans (le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)) (J86.E.select_slots Φ _ _ inj)) (hM.trans (le_mul_of_one_le_left (hF _) hC))
    rw [hΦ]; rfl
  · have : ∃ r : Fin (m^2) × Fin (m^2), (cel J m r.1 = K ∧ cel J m r.2 = L) ∧ ee b ε P hor c R₀ N ρ τ a m α.1 e e' r.1 r.2 γ ≠ 0 := by
      by_contra! h
      refine hpos.ne' (Finset.sum_eq_zero fun r _ => ?_)
      split_ifs with hr
      · rw [h r hr, norm_zero]
      · rfl
    obtain ⟨r, ⟨h1, h2⟩, h0⟩ := this
    subst h1 h2
    constructor
    · left
      by_contra hc
      exact h0 (hev _ _ _ _ _ _ (hn m hm hd r.1 e) α.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨0, tw_i (by decide) _ _⟩)
    · left
      by_contra hc
      exact h0 (hev _ _ _ _ _ _ (hn m hm hd r.2 e') α.1 (fun h' => hc (cl_units h')) γ hγ ∅ _ ⟨2, tw_j _ _ _ _⟩)
end adm

/-- **`Item4`** from the named inputs -/
theorem item4_of [Countable (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {T' : Type} [Fintype T'] {r₀ : Readout J T'} (hp : Interface.Probes b ε hor d J r₀ ρ τ 8)
    (hl : DenLoc b ε P hor d J c R₀ N) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) {a : Link d → E} (hn : NearAll J ρ τ a)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (hz : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (hs : ∀ {T : Type} [Fintype T], (Fintype.card T : ℝ) ≤ 8 → ∀ (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v),
      AEStronglyMeasurable (fun γ => cj b ε P hor c R₀ N ρ τ m u hu γ α v) (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 4) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.density) (hc' : 1 ≤ cs.current) :
    Item4 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) (nearby J) f o cs a ρ τ := by
  intro g hg
  filter_upwards [eventually_ge_atTop J] with m hm hd
  have m0 : 0 < m := jpos.trans_le hm
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  have mv (s s' e e' k l) : AEStronglyMeasurable (dv b ε P hor c R₀ N ρ τ f m s s' e e' k l) (Interface.law b ε P hor d J c R₀ N) := by
    unfold dv J86.E.pair
    simp only [tsum_fintype]
    refine Finset.aestronglyMeasurable_fun_sum _ fun α _ => Finset.aestronglyMeasurable_fun_sum _ fun x _ => Finset.aestronglyMeasurable_fun_sum _ fun y _ => ?_
    exact ((hs (by simp; norm_num) m _ (u4_mem J m s s' k l) α.1 _).const_smul (f e' y)).const_smul (f e x)
  have mw (e k) : Measurable (ww4 (J := J) ρ a m e k) := by
    unfold ww4 dd
    refine (ev_meas (d := d) (J := J) (ρ := cutO d ρ (bin J (m^2))) (cut8 hp (T := Unit) (by simp) m (fun _ => 0) (fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩)).ordm
      (fun g => g (k,a e) * g (k,a e)) ((measurable_pi_apply _).mul (measurable_pi_apply _)) (by simp)).neg
  haveI : NeZero (path b ε P hor d J c R₀ N q h₂).J := ‹NeZero J›
  refine ⟨_, ⟨XX b ε P hor c R₀ N ρ τ f a m, YY b ε P hor c R₀ N ρ τ f a m, fun K e => ?_, fun K e => ?_, fun α K L e e' => ?_, fun α K L e e' => ?_, rfl⟩, ?_⟩
  · unfold XX avB
    simp only [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul_const (Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_) _
    split_ifs
    · exact (mw e k).aestronglyMeasurable.mul (mv _ _ _ _ _ _)
    · exact aestronglyMeasurable_const
  · filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    change Packet (Sample (book F hF) f cs.density (nearby J) K K e e) _ _
    refine Packet.mono (packet_av (fun k => cel J m k = K) (fun k => ww4 ρ a m e k γ) (fun s s' k => dv b ε P hor c R₀ N ρ τ f m s s' e e k k γ) ?_)
      (ww4_sum ao m hd h₂ K e γ)
    rintro s s' k rfl
    exact dv_sample hF h8 hp hl (hz m) hm hc hγ f s s' e e k k
  · unfold YY avB
    simp only [div_eq_mul_inv]
    refine AEStronglyMeasurable.mul_const (Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun r _ => ?_) _
    split_ifs
    · exact (hs (by simp) m _ _ α.1 _).mul (mv _ _ _ _ _ _)
    · exact aestronglyMeasurable_const
  · filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    change AACorr (book F hF) cs.current α (book F hF) f cs.density (nearby J) K L e e' _
    exact yy_corr hF h8 hp hl hev hn (hz m) m0 hm hd hc hc' hγ f α K L e e'
  · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hg.le)
    rw [(T4_int f o a m 4 (hI m)).2]
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    dsimp only
    rw [four_eq ao]
    unfold J86.E.item5Value J86.E.diagValue J86.E.offValue
    simp only [tsum_fintype]
    rfl

/-- **term 5 of H.13 at the call sites: PROVED** -/
theorem s4 [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool} (hD : D.Good) :
    FH.V84KW.NeedAt rk b cst hor (FH.V84KW.S4 (D := D)) := by
  refine FH.V84KW.needAt_of (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := inp hD c hc A hA
  refine ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ F hF hl g o hg cs hk => ?_⟩
  have i := H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  exact item4_of _ h₂ F hF hl i.probes i.den i.ev i.near (FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂).ao
    (fun m u hu => i.zero (by simp; norm_num) m _ _) i.meas
    g o (fun m s s' e e' k l => i.int g o m s s' e e' k l 4) cs hk.1 hk.2.1
end FH.I4
#print axioms FH.I4.four_eq
#print axioms FH.I4.item4_of
#print axioms FH.I4.s4
