/-
K9_Ev. The bare part of (H19) at one history: one term per ordinary event
(`Ab_ev`), its limit along the m divisible by J (`Ab_lim`: the squares of
`J86S.Events`), its bound by the number of events (`Ab_le`), the mass of the
events of a cell (`Sb_cell`), and a bound of the rows at all times (`Vt_bd`).
-/
import FH.K9_Size

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz events)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)
open FH.W13.Phys (nE)
open RQ (EarlierT)
open FH.C86Q.TT
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E} {m : ℕ}

theorem onLink_01 (i : Link d) (a : Ac d) : onLink i a = 0 ∨ onLink i a = 1 := by
  unfold onLink; split
  · split_ifs
    · exact .inr rfl
    · exact .inl rfl
  · exact .inl rfl

/-- the number of ordinary events on the bond e in the bin k -/
def sb (J m : ℕ) (k : Fin (m^2)) (e : Link d) (γ : HB d J) : ℝ := ∑ i, if γ.1.2 i ∈ bin J (m^2) k then onLink e (γ.1.1.2.2 i) else 0

theorem sb_nn (k : Fin (m^2)) (e : Link d) (γ : HB d J) : 0 ≤ sb J m k e γ :=
  Finset.sum_nonneg fun i _ => by split_ifs; exacts [onLink_nn _ _, le_rfl]

theorem Sb_eq (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (k : Fin (m^2)) (e : Link d) (γ : HB d J) :
    Sb J ρ f l m k e γ = (sb J m k e γ : ℂ) := by
  unfold Sb sb
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (g : Fin (m^2) × E → ℂ) : V84Z.sl (p3 (d := d) (f e) (l e) k 0) g = g (k,l e) := by
    change ∑ z, ptest (d := d) k (l e) (.inr z) * g z = _
    simp [ptest]
  rw [h]
  unfold V84Z.slope
  generalize γ.1.1.2.2 i = q
  cases q with
  | inl x =>
    change (if _ then _ else _) = _
    dsimp only
    split_ifs
    · exact lo _ _ _
    · simp
  | inr z =>
    have : onLink e (.inr z : Ac d) = 0 := rfl
    simp [this]

/-- the bin of a time -/
theorem bin_iff (hm : 0 < m) {t : ℝ} (h0 : 0 < t) (h1 : t < J) :
    ∃ k : Fin (m^2), (k:ℕ) = ix J (m^2) t ∧ ∀ k', t ∈ bin J (m^2) k' ↔ k' = k := by
  have M0 : 0 < m^2 := by positivity
  have ht : t ∈ Set.Ioc (0:ℝ) J := ⟨h0, h1.le⟩
  refine ⟨⟨ix J (m^2) t, ix_lt (Jpos J) M0 ht⟩, rfl, fun k' => ⟨fun h => Fin.ext h.2.symm, ?_⟩⟩
  rintro rfl
  exact ⟨ht, rfl⟩

theorem cell_iff (hm : 0 < m) (hd : J ∣ m) {t : ℝ} {k : Fin (m^2)} (h : t ∈ bin J (m^2) k) (q : Fin J) :
    kc J k = q ↔ (q:ℝ) < t ∧ t ≤ q + 1 := by
  have c1 := FH.K8.bin_cell (J := J) (by positivity : 0 < m^2) (dvd_pow hd two_ne_zero) k h
  constructor
  · rintro rfl; exact c1
  · rintro ⟨h0, h1⟩
    have a : ((kc J k : ℕ) : ℝ) < q + 1 := c1.1.trans_le h1
    have a' : ((q : ℕ) : ℝ) < (kc J k : ℕ) + 1 := h0.trans_le c1.2
    have b1 : (kc J k : ℕ) < q + 1 := by exact_mod_cast a
    have b2 : (q : ℕ) < (kc J k : ℕ) + 1 := by exact_mod_cast a'
    exact Fin.ext (by omega)

/-- **one term per event** -/
theorem Ab_ev (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (hm : 0 < m) (hd : J ∣ m) (z : Link d × Fin J) (γ : HB d J) :
    Ab b ε P hor J c R₀ N ρ f o l m z γ = ∑ i, if (z.2:ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ z.2 + 1 then (onLink z.1 (γ.1.1.2.2 i) : ℂ) *
      avB (fun s s' => (Vt b ε P hor J c R₀ N (f z.1) (FH.V84S.pt J m 1 s (ix J (m^2) (γ.1.2 i))) γ - o z.1) *
        (Vt b ε P hor J c R₀ N (f z.1) (FH.V84S.pt J m 2 s' (ix J (m^2) (γ.1.2 i))) γ - o z.1)) else 0 := by
  have e (g : Bool → Bool → Fin (m^2) → ℂ) : avB (fun s s' => ∑ k, if kc J k = z.2 then Sb J ρ f l m k z.1 γ * g s s' k else 0) =
      ∑ i, avB fun s s' => ∑ k, if γ.1.2 i ∈ bin J (m^2) k then (if kc J k = z.2 then (onLink z.1 (γ.1.1.2.2 i) : ℂ) * g s s' k else 0) else 0 := by
    rw [← avB_sum]; congr 1; funext s s'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Sb_eq lo]
    unfold sb
    by_cases h : kc J k = z.2
    · simp only [h, if_true, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    · simp [h]
  unfold Ab
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk, hb⟩ := bin_iff (J := J) hm (γ.2.tm i).1 (γ.2.tm i).2
  have hc := cell_iff hm hd ((hb k).2 rfl) z.2
  simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : kc J k = z.2
  · rw [if_pos (hc.1 h)]
    simp only [if_pos h]
    rw [← FH.K8.mul_avB]
    simp only [Ww, Bool.false_eq_true, if_false, if_true, hk]
  · rw [if_neg fun h' => h (hc.2 h')]
    simp only [if_neg h]
    exact avB_zero fun _ _ => rfl

theorem Ab_le (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (hm : 0 < m) (hd : J ∣ m) (z : Link d × Fin J) (γ : HB d J)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖Vt b ε P hor J c R₀ N (f z.1) u γ - o z.1‖ ≤ C) :
    ‖Ab b ε P hor J c R₀ N ρ f o l m z γ‖ ≤ (C*C) * nE γ.1 := by
  rw [Ab_ev lo hm hd]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (C*C) fun i _ => ?_).trans (le_of_eq ?_))
  · split_ifs
    · rw [norm_mul]
      have h1 : ‖(onLink z.1 (γ.1.1.2.2 i) : ℂ)‖ ≤ 1 := by
        rcases onLink_01 z.1 (γ.1.1.2.2 i) with h | h <;> simp [h]
      have h2 := avB_norm (g := fun s s' => (Vt b ε P hor J c R₀ N (f z.1) (FH.V84S.pt J m 1 s (ix J (m^2) (γ.1.2 i))) γ - o z.1) *
        (Vt b ε P hor J c R₀ N (f z.1) (FH.V84S.pt J m 2 s' (ix J (m^2) (γ.1.2 i))) γ - o z.1)) (C := C*C) fun s s' => by
          rw [norm_mul]; exact mul_le_mul (h _) (h _) (norm_nonneg _) hC
      calc _ ≤ 1 * (C*C) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_zero]; positivity
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]; rfl

/-- the events of a cell, over all its bins -/
theorem Sb_cell (hm : 0 < m) (hd : J ∣ m) (q : Fin J) (e : Link d) (γ : HB d J) :
    ∑ k : Fin (m^2), (if kc J k = q then sb J m k e γ else 0) = evs (onLink e) q 0 1 γ.1 := by
  unfold sb evs
  have : ∀ k : Fin (m^2), (if kc J k = q then ∑ i, (if γ.1.2 i ∈ bin J (m^2) k then onLink e (γ.1.1.2.2 i) else 0) else 0) =
      ∑ i, if γ.1.2 i ∈ bin J (m^2) k then (if kc J k = q then onLink e (γ.1.1.2.2 i) else 0) else 0 := fun k => by
    by_cases h : kc J k = q <;> simp [h]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk, hb⟩ := bin_iff (J := J) hm (γ.2.tm i).1 (γ.2.tm i).2
  have hc := cell_iff hm hd ((hb k).2 rfl) q
  simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc, add_zero]

/-- the m which are multiples of J -/
def FJ (J : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {m | J ∣ m}

theorem FJ_ev {p : ℕ → Prop} (h : ∀ᶠ m in atTop, J ∣ m → p m) : ∀ᶠ m in FJ J, p m := eventually_inf_principal.2 h
theorem FJ_dvd : ∀ᶠ m in FJ J, 0 < m ∧ J ∣ m := FJ_ev ((eventually_gt_atTop 0).mono fun m h h' => ⟨h, h'⟩)
instance : (FJ J).NeBot := by
  refine inf_principal_neBot_iff.2 fun U hU => ?_
  obtain ⟨n, hn⟩ := mem_atTop_sets.1 hU
  exact ⟨J*n, hn _ (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne J))), dvd_mul_right _ _⟩
instance : (FJ J).IsCountablyGenerated := by unfold FJ; infer_instance

section lim
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

theorem square_ev (z : Link d × Fin J) (γ : HB d J) : (events P J c R₀ N q h₂).square f o z γ =
    ∑ i, if (z.2:ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ z.2 + 1 then onLink z.1 (γ.1.1.2.2 i) * HR.Rmid 𝐐 f o z.1 z.2 (γ.1.2 i - z.2) γ ^ 2 else 0 := by
  unfold J86S.Events.square events
  dsimp only
  rw [Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Fin.valEmbedding i < γ.1.1.1 := i.isLt
  simp only [dif_pos hi]
  rcases onLink_01 z.1 (γ.1.1.2.2 i) with h0 | h0
  · simp [h0]
  · simp only [h0, ne_eq, one_ne_zero, not_false_eq_true, true_and, one_mul]
    rfl

include hD h hm hloc h9 hν hδ hC
/-- **the bare limit** -/
theorem Ab_lim (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ)
    (hl : Lefts q h₂ P J c R₀ N γ) (z : Link d × Fin J) :
    Tendsto (fun m => Ab b ε P hor J c R₀ N ρ f o l m z γ) (FJ J) (𝓝 (((events P J c R₀ N q h₂).square f o z γ : ℝ) : ℂ)) := by
  rw [square_ev, Complex.ofReal_sum]
  have key (i) := fun (h0 : (z.2:ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ z.2 + 1) => by
    have h1 : γ.1.2 i - z.2 < 1 := by
      have n := hγ.2.1 i ((z.2:ℕ)+1)
      push_cast at n
      linarith [lt_of_le_of_ne h0.2 n]
    have a := av_lim q h₂ hD h hm hloc h9 hν hδ hC hγ hl f o z.1 z.1 z.2 z.2 (s := γ.1.2 i - z.2) (s' := γ.1.2 i - z.2)
      (by linarith [h0.1]) h1 (by linarith [h0.1]) h1 (cc := 1) (cc' := 2) one_pos two_pos
    simp only [add_sub_cancel] at a
    exact (a.mono_left (inf_le_left : FJ J ≤ atTop)).const_mul (onLink z.1 (γ.1.1.2.2 i) : ℂ)
  refine (tendsto_finset_sum Finset.univ fun i _ => ?_).congr' (FJ_dvd.mono fun m hm' => (Ab_ev (f := f) (o := o) lo hm'.1 hm'.2 z γ).symm)
  by_cases h0 : (z.2:ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ z.2 + 1
  · simp only [if_pos h0]
    have := key i h0
    refine (this.congr fun m => ?_).trans_eq ?_
    · simp only [Vt_in _ (pt_mem (Jpos J) _ _ _ _)]
    · push_cast; ring_nf
  · simp only [if_neg h0, Complex.ofReal_zero]; exact tendsto_const_nhds
end lim

/-- a bound of the rows at all times and all retained histories -/
theorem Vt_bd {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (g : HI.Site d → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ ∈ Tz d J, ∀ u, ‖Vt b ε P hor J c R₀ N g u γ‖ ≤ C := by
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  obtain ⟨K, K0, hK⟩ := probes_bound (fun _ : Fin 4 => V84Z.row (E := Empty) g ()) ((List.finRange 4).filter (· ∈ ({1} : Finset (Fin 4))))
  have F0 : 0 ≤ ∑ a : Lab' b ε P hor d J c R₀ N, F a.1 := Finset.sum_nonneg fun a _ => hF _
  refine ⟨∑ t : Unit, ∑ x, ‖V84Z.row (E := Empty) g () (.inl (t,x))‖ * 6 + K * ∑ a : Lab' b ε P hor d J c R₀ N, F a.1, by positivity, fun γ hγ u => ?_⟩
  unfold Vt
  split_ifs with hu
  swap
  · rw [norm_zero]; positivity
  unfold Vc
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold V84Z.rd
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (dens_le _ _ γ t x) (norm_nonneg _)
  · refine (hK _ _).trans (mul_le_mul_of_nonneg_left ?_ K0)
    have p : Interface.Probes b ε hor d J (Readout.sample (fun _ : Unit => u) fun _ => hu) (fun _ _ (e : Empty) => (e.elim : ℂ))
        (fun _ (_ : (Ysy b ε hor d).V) (e : Empty) => (e.elim : ℂ)) 8 := by
      have := RQ.probes_up (B₂ := 8) (by simp) (FH.W13.Phys.sample_probes (FH.B86T.Phys.none_probes b ε hor d J (B := 8) (by norm_num)) (fun _ : Unit => u) fun _ => hu)
      exact this
    unfold Jet.mass
    calc _ ≤ ∑ v, ∑ a : Lab' b ε P hor d J c R₀ N, ‖(Interface.potN b ε P hor d J c R₀ (Readout.sample (fun _ : Unit => u) fun _ => hu)
          (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) N).val a.1 γ ∅ v‖ := Finset.sum_le_sum fun v _ => by
          rw [on_lab]; exact norm_sum_le _ _
      _ = _ := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun a _ => h8.dom _ _ _ p a.1 γ hγ ∅
end FH.K9
#print axioms FH.K9.Ab_ev
#print axioms FH.K9.Ab_le
#print axioms FH.K9.Sb_cell
#print axioms FH.K9.Ab_lim
#print axioms FH.K9.Vt_bd
