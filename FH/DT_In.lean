/-
FH.DT_In: the count of the records of Lemma D.11 for fixed cut events (l. 3295-3297). If no record at the placement `y` satisfies `CellRecOk`, every good history belongs to a record (end word `u`, scales `κ`) one of whose choices of the
half times has an open kernel below `exp x'`; summing the inequality for one history over the internal moves gives at most (number of records) × `(τ/2)^k e^{K₁+K₂} exp x'` (`inner`). No axioms, no `sorry`.
-/
import FH.DT_Ker
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
/-- regular closed histories on the torus: those that carry the mass of `ZperF` at a time shift `y.2` -/
structure RegT (m : ℕ) (y : Site × ℝ) (h : THist) : Prop where
  srt : h.2.Pairwise fun e e' => e.1 < e'.1
  rng : ∀ e ∈ h.2, 0 < e.1 ∧ e.1 < m
  ne : ∀ e ∈ h.2, e.1 ≠ y.2
  mv : ∀ e ∈ h.2, Mv m e.2
  run : run (h.timed m) h.1 = some h.1
  out : ∀ x ∉ bxS m (0, 0), h.1 x = .e
/-- numerical conditions -/
structure Num (S : State) (m : ℕ) (a ε K₂ : ℝ) : Prop where
  n1 : ∀ k : ℕ, (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) → k * ((2 * (S.P.K : ℝ) ^ 2) ^ (-(4 * S.P.σ)) * (m : ℝ) ^ (4 * S.P.σ) + 6 * Real.log m + 7) + (m : ℝ) ^ S.P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m ≤ ε * (a ^ 2 * (m : ℝ) ^ 3)
  n2 : ∀ k : ℕ, (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) → S.P.τ * |S.P.μ| * (4 * (m : ℝ) ^ 2 * (k * ((m : ℝ) ^ 6)⁻¹)) ≤ K₂
abbrev WW (m : ℕ) := {x // x ∈ (cubeBox (m / b₀)).sites} → Letter
/-- weight of a good history -/
def Wg (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (E : THist → Prop) (w : WW m) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ :=
  wT P Ψ m 0 (w0 m w) ev ts * FH.ind E (tH (w0 m w) ts ev)
theorem w0_wp {m : ℕ} (hd : b₀ ∣ m) (hm : 0 < m) (v : Word) : wp m (w0 m fun x => v x.1) = wp m v := by
  funext x; unfold wp w0; rw [dif_pos (by rw [cube_sites hd hm]; exact red_bx hm x)]
section
variable {S : State} {Ψ : ℕ → History → ℝ} {m : ℕ} (hm : 0 < m) (hd : b₀ ∣ m) {y : Site × ℝ} {cp C' M₀ CH a ε K₁ K₂ x' : ℝ} {u : V3_D}
/-- a record one of whose choices has a small kernel -/
def Bd (S : State) (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (x' : ℝ) {k : ℕ} (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (v : Word) (κ : Fin k → ℕ) : Prop :=
  ∃ αβ : (Fin k → ℝ) × (Fin k → ℝ), αβ.1 ∈ (mkR m y v s e1 κ).times ∧ αβ.2 ∈ (mkR m y v s e1 κ).times ∧
    kernelNo S.P (PhiDel S.Φ (cutBox m hm y)) (cutBox m hm y) ((mkR m y v s e1 κ).data αβ.1 αβ.2) (mkR m y v s e1 κ).forbidden ≤ er (Real.exp x')
set_option maxHeartbeats 1000000 in
include hd in
/-- **the inner sum** -/
theorem inner (ok : PotOk S.P S.Φ) (me : DR.MeasOk S.Φ) (a0 : a ≠ 0) (ε0 : 0 ≤ ε) (y0 : 0 ≤ y.2) (y1 : y.2 < m) (N : Num S m a ε K₂)
    (hΨ : ∀ h, RegT m y h → Ψ m ⟨h.1, h.timed m⟩ ≤ PhiDel S.Φ (cutBox m hm y) (boxH m y h) + K₁)
    (hx : x' = S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3))
    (NR : ∀ (v : V3_D) (r : CellRec), r.y = y → (cp * M₀ / 2 ≤ dot3_D u v ∧ Real.sqrt (V3_D.sq v) ≤ C' * M₀) → ¬ CellRecOk S CH a ε m hm v r)
    (w : WW m) {k : ℕ} {s : Fin k → ℝ} (hs : s ∈ Sx 0 (m : ℝ) k) (hsy : ∀ i, s i ≠ y.2) {e1 : Fin k → FreeEvent} (c1 : ∀ i, Crs m y.1 (e1 i)) :
    J 0 (m : ℝ) (fun M => HX.Sh.ind (∀ z ∈ M, ¬ Crs m y.1 z.2) * up (Wg S.P Ψ m (GoodT S.P cp C' M₀ CH a m hm u y) w) (ms s e1 + M)) ≤
      HX.Sh.ind ((2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) ∧ ∀ i, Mv m (e1 i)) *
        (Fintype.card (WW m × (Fin k → Fin (⌊2 * (ε * (a ^ 2 * (m : ℝ) ^ 3))⌋₊ + 1))) * er ((S.P.τ / 2) ^ k * Real.exp (K₁ + K₂) * Real.exp x')) := by
  classical
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  have τ0 := S.P.hτ
  set Sc := ⌊2 * (ε * (a ^ 2 * (m : ℝ) ^ 3))⌋₊ with hSc
  let cst : ℝ≥0∞ := er ((S.P.τ / 2) ^ k * Real.exp (K₁ + K₂))
  let C := WW m × (Fin k → Fin (Sc + 1))
  let vv : C → Word := fun c => wp m (w0 m c.1)
  let kk : C → Fin k → ℕ := fun c j => c.2 j
  let A : C → Multiset Ev → ℝ≥0∞ := fun c M => if h : Bd S m hm y x' s e1 (vv c) (kk c) then
    cst * GT S m hm y ((mkR m y (vv c) s e1 (kk c)).data h.choose.1 h.choose.2) (mkR m y (vv c) s e1 (kk c)).forbidden M else 0
  have mA : ∀ c, MM (A c) := fun c n ev => by
    by_cases h : Bd S m hm y x' s e1 (vv c) (kk c)
    · simp only [A, dif_pos h]; exact (GT_mm ok me hm y _ (forb_meas _) n ev).const_mul _
    · simp only [A, dif_neg h]; exact measurable_const
  have iA : ∀ c, J 0 (m : ℝ) (A c) ≤ er ((S.P.τ / 2) ^ k * Real.exp (K₁ + K₂) * Real.exp x') := fun c => by
    by_cases h : Bd S m hm y x' s e1 (vv c) (kk c)
    · have : A c = fun M => cst * GT S m hm y ((mkR m y (vv c) s e1 (kk c)).data h.choose.1 h.choose.2) (mkR m y (vv c) s e1 (kk c)).forbidden M := by funext M; simp only [A, dif_pos h]
      rw [this, J_mul (GT_mm ok me hm y _ (forb_meas _)), ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_left' ((no_rot ok me hm y0 y1 _ (forb_meas _)).trans h.choose_spec.2.2) _
    · have : A c = fun M => 0 := by funext M; simp only [A, dif_neg h]
      rw [this]; unfold J; simp
  -- one history
  have pt : ∀ (l : ℕ) (t : Fin l → ℝ) (e2 : Fin l → FreeEvent), t ∈ Sx 0 (m : ℝ) l → (∀ i, t i ∉ insert y.2 (Set.range s)) →
      HX.Sh.ind (∀ z ∈ ms t e2, ¬ Crs m y.1 z.2) * up (Wg S.P Ψ m (GoodT S.P cp C' M₀ CH a m hm u y) w) (ms s e1 + ms t e2) ≤
        HX.Sh.ind ((2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) ∧ ∀ i, Mv m (e1 i)) * ∑ c, A c (ms t e2) := fun l t e2 ht hS => by
    by_cases c3 : ∀ z ∈ ms t e2, ¬ Crs m y.1 z.2
    swap; · rw [ind_f c3, zero_mul]; exact zero_le _
    rw [ind_t c3, one_mul]
    have nd : ((ms s e1 + ms t e2).map Prod.fst).Nodup := by
      rw [Multiset.map_add]
      have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
        unfold ms at hr; rw [Multiset.map_map] at hr
        obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
      refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.1.injective, ms_nodup.2 ht.1.injective, Multiset.disjoint_left.2 fun {r} h3 h4 => ?_⟩
      obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
      exact hS j (Or.inr ⟨i, hj.symm⟩)
    obtain ⟨n, ts, ev, mo, eM⟩ := srt_ex nd
    rw [← eM, up_eq _ _ mo]
    by_cases h0 : Wg S.P Ψ m (GoodT S.P cp C' M₀ CH a m hm u y) w n ts ev = 0
    · rw [h0]; exact zero_le _
    have g : GoodT S.P cp C' M₀ CH a m hm u y (tH (w0 m w) ts ev) := by
      by_contra h; exact h0 (by unfold Wg FH.ind; rw [if_neg h, mul_zero])
    have q : (∀ i, ∃ x h a b' a' b'', ev i = .move x h a b' a' b'' ∧ x ∈ (cubeBox (m / b₀)).sites ∧ ordMove a b' a' b'' = true) ∧ run ((tH (w0 m w) ts ev).timed m) (w0 m w) = some (w0 m w) := by
      by_contra h; exact h0 (by unfold Wg wT; rw [if_neg h, zero_mul])
    have mv : ∀ i, Mv m (ev i) := fun i => by
      obtain ⟨x, o, a, b, a', b', h1, h2, h3⟩ := q.1 i; exact ⟨x, o, a, b, a', b', h1, by rw [cube_sites hd hm] at h2; exact h2, h3⟩
    have hr := q.2
    have hr' := hr; rw [timed_bT mo mv] at hr'
    have rng : ∀ i, 0 < ts i ∧ ts i < (m : ℝ) := by
      refine (ms_forall (p := fun t (_ : FreeEvent) => 0 < t ∧ t < (m : ℝ)) (ev := ev)).1 ?_
      rw [eM]; intro z hz
      rcases Multiset.mem_add.1 hz with h | h
      · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (m : ℝ))).2 hs.2 z h
      · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (m : ℝ))).2 ht.2 z h
    have ne : ∀ i, ts i ≠ y.2 := by
      refine (ms_forall (p := fun t (_ : FreeEvent) => t ≠ y.2) (ev := ev)).1 ?_
      rw [eM]; intro z hz
      rcases Multiset.mem_add.1 hz with h | h
      · exact (ms_forall (p := fun t _ => t ≠ y.2)).2 hsy z h
      · exact (ms_forall (p := fun t _ => t ≠ y.2)).2 (fun i h => hS i (Or.inl h)) z h
    have hp : (lst s e1 ++ lst t e2).Perm (lst ts ev) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← ms_list, ← ms_list, ← ms_list, eM]
    have C0 : Cfg0 m y ts ev s e1 t e2 := ⟨y0, y1, mo, rng, ne, mv, hs.1, ht.1, hp, c1, (ms_forall (p := fun _ e => ¬ Crs m y.1 e)).1 c3, fun _ => le_rfl, fun _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩
    set h := tH (w0 m w) ts ev with hh
    -- size
    have ck : (2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) := by
      refine le_trans (le_of_eq ?_) g.2.1.cnt
      rw [(C0.acts_perm (w0 m w) (w0 m w) fun _ => 0).length_eq, data_mv, List.length_map]; unfold lI
      simp; ring
    rw [ind_t ⟨ck, C0.mvs⟩, one_mul]
    -- scales
    obtain ⟨κ, k1, k2, k3, k4⟩ := dy_choice (w := w0 m w) hm C0 S.P (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
    have Gs : ∑ j, Gj S.P m h (s j) ≤ (m : ℝ) ^ S.P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m := by
      refine le_trans (le_of_eq ?_) g.2.2
      have p1 := hp.symm.filter fun e => !(cutActs m y e).isEmpty
      have f1 : (lst s e1).filter (fun e => !(cutActs m y e).isEmpty) = lst s e1 := List.filter_eq_self.2 fun z hz => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
        simpa using crs_iff.2 (c1 j)
      have f2 : (lst t e2).filter (fun e => !(cutActs m y e).isEmpty) = [] := List.filter_eq_nil_iff.2 fun z hz => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz
        simpa using fun h => C0.c2 j (crs_iff.1 h)
      rw [List.filter_append, f1, f2, List.append_nil] at p1
      have p2 := (p1.map fun e => Gj S.P m h e.1).sum_eq
      refine Eq.trans ?_ p2.symm
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    have sh : ∑ j, κ j * Real.log 2 ≤ ε * (a ^ 2 * (m : ℝ) ^ 3) := by have := N.n1 k ck; linarith [k4, Gs]
    have l2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
    have kS : ∀ j, κ j < Sc + 1 := fun j => by
      have h1 : κ j * Real.log 2 ≤ ε * (a ^ 2 * (m : ℝ) ^ 3) := (Finset.single_le_sum (f := fun j => (κ j : ℝ) * Real.log 2) (fun i _ => by positivity) (Finset.mem_univ j)).trans sh
      have h2 : (κ j : ℝ) * (1 / 2) ≤ κ j * Real.log 2 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg _)
      exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
    -- the record of the history
    let c : C := (fun x => h.word m (liftR m 0 y.2) x.1, fun j => ⟨κ j, kS j⟩)
    have vc : vv c = cutWord m y h := w0_wp hd hm (h.word m (liftR m 0 y.2))
    have kc : kk c = κ := rfl
    have B : Bd S m hm y x' s e1 (vv c) (kk c) := by
      rw [vc, kc]; by_contra hB
      refine NR (velT S.P a m h) (mkR m y (cutWord m y h) s e1 κ) rfl g.1 (cell_ok hm C0 k3 hd a0 hr' k1 g.2.1 sh fun α hα β hβ => ?_)
      rw [low_iff, ← hx]
      by_contra h'
      exact hB ⟨(α, β), hα, hβ, (not_le.1 h').le⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => A c (ms t e2)) (fun _ _ => zero_le _) (Finset.mem_univ c))
    simp only [A, dif_pos B]
    obtain ⟨b1, b2, -⟩ := B.choose_spec
    set α := B.choose.1; set β := B.choose.2
    have D := C0.ofmid hm (κ := kk c) (wr := vv c) k3 b1 b2
    have F := C0.forb hm (κ := kk c) (wr := vv c) k3
    have mt : ∀ z ∈ ms t e2, Mv m z.2 := (ms_forall (p := fun _ e => Mv m e)).2 C0.mvt
    unfold GT GN
    have mp : (ms t e2).map (lfY m y) = ms (fun i => rr m y.2 (t i)) (fun i => lfE m y.1 (e2 i)) := by unfold ms; rw [Multiset.map_map]; rfl
    rw [ind_t mt, one_mul, mp, ind_t ((ms_forall (p := fun t _ => t ∉ (mkR m y (vv c) s e1 (kk c)).forbidden)).2 F), one_mul]
    have nd' : ((ms (fun i => rr m y.2 (t i)) (fun i => lfE m y.1 (e2 i))).map Prod.fst).Nodup := by
      refine ms_nodup.2 fun i j e => ?_
      obtain ⟨i0, h1, -⟩ := C0.tx i; obtain ⟨j0, h2, -⟩ := C0.tx j
      rw [← h1, ← h2] at e
      have := C0.rr_inj e; subst this
      exact C0.tm.injective (h1.symm.trans h2)
    obtain ⟨n', ts', ev', mo', eM'⟩ := srt_ex nd'
    rw [← eM', up_eq _ _ mo']
    have hℓ : (lst ts' ev').Perm ((lst t e2).map (lfY m y)) := by
      rw [← Multiset.coe_eq_coe, ← ms_list, eM', ← mp, ms_list]; rfl
    have R : RegT m y h := by
      have me : ∀ e ∈ h.2, ∃ i, e = (ts i, ev i) := fun e he => by obtain ⟨i, h⟩ := (List.mem_ofFn' _ _).1 he; exact ⟨i, h.symm⟩
      refine ⟨by rw [hh]; unfold tH; exact List.pairwise_ofFn.2 fun i j h => mo h, fun e he => ?_, fun e he => ?_, fun e he => ?_, hr, fun x hx => ?_⟩
      · obtain ⟨i, rfl⟩ := me e he; exact rng i
      · obtain ⟨i, rfl⟩ := me e he; exact ne i
      · obtain ⟨i, rfl⟩ := me e he; exact mv i
      · show w0 m w x = _; unfold w0; rw [dif_neg (by rw [cube_sites hd hm]; exact hx)]
    have one := D.one_pt hm2 (rd := ok.reads) (P := S.P) (Ψ := Ψ) hd hm hr' hℓ (kk c) (hΨ h R)
    unfold Wg FH.ind; rw [if_pos g, mul_one]
    refine one.trans ?_
    rw [← hh, ← vc]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))) (le_of_eq (weight_wL ..).symm)
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    refine add_le_add le_rfl (le_trans ?_ (N.n2 k ck))
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    refine (Finset.sum_le_sum fun j _ => k2 j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (J_le (G' := fun M => HX.Sh.ind ((2 * k : ℝ) ≤ (m : ℝ) ^ (2 + 3 * S.P.σ) ∧ ∀ i, Mv m (e1 i)) * ∑ c, A c M) ((Set.finite_range s).insert y.2).countable pt).trans ?_
  rw [J_mul fun n ev => Finset.measurable_sum _ fun c _ => mA c n ev]
  refine mul_le_mul_left' ?_ _
  have e : (fun M => ∑ c, A c M) = fun M => ∑' c, A c M := by funext M; rw [tsum_fintype]
  rw [e, J_tsum mA, tsum_fintype]
  refine (Finset.sum_le_sum fun c _ => iA c).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end
end FH.DT
#print axioms FH.DT.inner
