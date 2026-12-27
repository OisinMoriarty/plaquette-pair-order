/-
FH.HX_WZR: **opening a torus** (`tor_open`): for every potential with (A1), `Z_per(d × d × d) ≤ e^{(56+4224τ)d²} · sup Z^open` over the unrestricted walls of the cube. No axioms, no `sorry`.
-/
import FH.HX_WZQ
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FHG FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
theorem perW_red {d : ℕ} (w : Fin d × Fin d → Letter) (x : Site) : perW w (redT d x) = perW w x := by
  unfold perW; split_ifs with h
  · congr 1; simp only [redT, Int.emod_emod]
  · rfl
/-- the wall made by the moves across the seams is unrestricted -/
theorem recT_unr {d : ℕ} (hd : 2 ≤ d) (w : Word) {L : List Ev} (h : ∀ y ∈ L, okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) : FHG.Unrestr (tbox d d) (recT d w L) := by
  intro a ha
  obtain ⟨⟨t, e⟩, hy, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨ok, hw, t0, t1⟩ := h _ hy
  obtain ⟨x, o, a1, b, a', b', he, hx, hn⟩ := wr_move ok hw
  dsimp only at he t0 t1; subst he
  have q1 : (tbox d d).t1 = d := by simp [tbox, Box.t1, show 0 < d by omega]
  have hx' := (mem_bx (d := d) x).1 hx
  have hn' : ¬ ((0 ≤ (FH.nbr x o).1 ∧ (FH.nbr x o).1 < d) ∧ (0 ≤ (FH.nbr x o).2 ∧ (FH.nbr x o).2 < d)) := fun h => hn ((mem_bx _).2 h)
  have rb := red_bx (d := d) (by omega) (FH.nbr x o)
  simp only [hvT, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨rfl, hx, t0, by rw [q1]; exact t1, if o then .x1hi else .x2hi, ?_⟩
    cases o
    · have : (d:ℤ) ≤ x.2 + 1 := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      have : (d:ℝ) ≤ x.2 + 1 := by exact_mod_cast this
      simp only [Bool.false_eq_true, if_false, faceDepth, tbox, Int.cast_zero]; linarith
    · have : (d:ℤ) ≤ x.1 + 1 := by simp only [FH.nbr, if_true] at hn'; omega
      have : (d:ℝ) ≤ x.1 + 1 := by exact_mod_cast this
      simp only [if_true, faceDepth, tbox, Int.cast_zero]; linarith
  · refine ⟨rfl, rb, t0, by rw [q1]; exact t1, if o then .x1lo else .x2lo, ?_⟩
    cases o
    · have : x.2 + 1 = d := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this]
    · have : x.1 + 1 = d := by simp only [FH.nbr, if_true] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this]
theorem wr_ring {d : ℕ} {e : FreeEvent} (h : okT d e) (hw : Wr d e) : e ∈ BR.evs (ring (tbox d d)) := by
  obtain ⟨x, o, a, b, a', b', rfl, hx, hn⟩ := wr_move h hw
  have hx' := (mem_bx (d := d) x).1 hx
  have hn' : ¬ ((0 ≤ (FH.nbr x o).1 ∧ (FH.nbr x o).1 < d) ∧ (0 ≤ (FH.nbr x o).2 ∧ (FH.nbr x o).2 < d)) := fun h => hn ((mem_bx _).2 h)
  have : x ∈ ring (tbox d d) := Finset.mem_filter.2 ⟨hx, by
    show x.1 = 0 ∨ x.1 = 0 + (d:ℤ) - 1 ∨ x.2 = 0 ∨ x.2 = 0 + (d:ℤ) - 1
    cases o <;> simp only [FH.nbr, Bool.false_eq_true, if_false, if_true] at hn' <;> omega⟩
  unfold BR.evs
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, o, a, b, a', b'), Finset.mem_product.2 ⟨this, Finset.mem_univ _⟩, rfl⟩)
set_option maxHeartbeats 1000000 in
/-- the sum over one word -/
theorem tor_w {d : ℕ} (hd : 2 ≤ d) {P : Params} {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {b : Fin 3 → ℝ} (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {w : Word} (hw : ∀ x, w (redT d x) = w x) :
    ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (tbox d d) n, weightT P g (Fld.of b) Φ (FH.P.TH d d w ts ev) ≤
      er (Real.exp ((2 * (bdC (tbox d d)).card + 64) * ε₀)) * SS P g b Φ (tbox d d) * er (Real.exp (2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0))) := by
  classical
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hτ := P.hτ
  have q1 : (tbox d d).t1 = d := by simp [tbox, Box.t1, show 0 < d by omega]
  have sx : ∀ n, simplex (tbox d d) n = Sx 0 d n := fun n => by unfold simplex Sx; rw [q1]; rfl
  let W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞ := fun n ts ev => weightT P g (Fld.of b) Φ (FH.P.TH d d w ts ev)
  have mG : MM (FH.HX.Sh.up W) := up_meas W fun n ev => FH.P.weightT_meas hΦ.toPotOkM P g d d w (Fld.of b) ev
  simp only [sx]
  rw [show ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx 0 d n, weightT P g (Fld.of b) Φ (FH.P.TH d d w ts ev) = J 0 d (FH.HX.Sh.up W) from (J_up W).symm]
  rw [shuffleT mG 0 d (p := fun _ e => Wr d e) fun e => MeasurableSet.const _]
  set K := er (Real.exp ((2 * ((bdC (tbox d d)).card : ℝ) + 64) * ε₀)) with hK
  set A : ℝ := 2 * P.τ * (BR.evs (ring (tbox d d))).card with hA
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ BR.evs (ring (tbox d d)) then er (2 * P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er A := by
    rw [tsum_eq_sum (s := BR.evs (ring (tbox d d))) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans ?_ (exp_sum κ hd0 (by positivity) hκ (K * SS P g b Φ (tbox d d)))
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => setLIntegral_mono' (Sx_meas _ _ k) fun s hs => ?_
  by_cases c1 : ∀ i, Wr d (e1 i)
  swap; · rw [ind_f c1, zero_mul]; exact zero_le _
  rw [ind_t c1, one_mul]
  by_cases ok : ∀ i, okT d (e1 i)
  swap
  · refine le_trans (le_of_eq ?_) (zero_le _)
    have z : J 0 d (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Wr d x.2) * FH.HX.Sh.up W (ms s e1 + M)) = J 0 d fun _ => 0 := J_congr fun M => by
      have : FH.HX.Sh.up W (ms s e1 + M) = 0 := by
        unfold FH.HX.Sh.up; refine le_antisymm (iSup_le fun n => iSup_le fun ts => iSup_le fun ev => iSup_le fun ⟨_, e⟩ => ?_) (zero_le _)
        refine le_of_eq (if_neg fun h => ok fun i => ?_)
        have : (s i, e1 i) ∈ ms ts ev := by rw [e]; exact Multiset.mem_add.2 (Or.inl (by unfold ms; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩))
        unfold ms at this; obtain ⟨j, -, h'⟩ := Multiset.mem_map.1 this
        have := h.1 j; rw [show (FH.P.TH d d w ts ev).fl.2.2 j = ev j from rfl, show ev j = e1 i from congrArg Prod.snd h'] at this; exact this
      rw [this, mul_zero]
    rw [z]; unfold J; simp
  set lam := recT d w (lst s e1) with hlam
  have unr : FHG.Unrestr (tbox d d) lam := recT_unr hd w (lst_forall.2 fun i => ⟨ok i, c1 i, hs.2 i⟩)
  have mk : MM (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (tbox d d) .open_ []) (tbox d d) w w lam.timed)) := up_meas _ fun n ev => FH.P.weight_meas hΦ.toPotOkM P g b (tbox d d) .open_ _ _ _ ev
  have st : J 0 d (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Wr d x.2) * FH.HX.Sh.up W (ms s e1 + M)) ≤ J 0 d fun M => (K * er ((lst s e1).map (ampL P g b)).prod) * FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (tbox d d) .open_ []) (tbox d d) w w lam.timed) M := by
    refine J_le (Set.finite_range s).countable fun n t ev ht hS => ?_
    by_cases c3 : ∀ x ∈ ms t ev, ¬ Wr d x.2
    swap; · rw [ind_f c3, zero_mul]; exact zero_le _
    rw [ind_t c3, one_mul]
    have nd : ((ms s e1 + ms t ev).map Prod.fst).Nodup := by
      rw [Multiset.map_add]
      have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
        unfold ms at hr; rw [Multiset.map_map] at hr
        obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
      refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.1.injective, ms_nodup.2 ht.1.injective, Multiset.disjoint_left.2 fun {r} h3 h4 => ?_⟩
      obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
      exact hS j ⟨i, hj.symm⟩
    obtain ⟨N, ts, ev', hm, eM⟩ := srt_ex nd
    rw [← eM, up_eq _ _ hm]
    by_cases h0 : W N ts ev' = 0
    · rw [h0]; exact zero_le _
    have C : (∀ i, okT d (ev' i)) ∧ ∃ v, run (FH.P.TH d d w ts ev').acts w = some v ∧ ∀ x ∈ (tbox d 1).sites, v x = w x := by
      by_contra h; exact h0 (if_neg h)
    have rng : ∀ y ∈ ms ts ev', 0 < y.1 ∧ y.1 < d := by
      rw [eM]; intro y hy
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (d:ℝ))).2 hs.2 y hy
      · exact (ms_forall (p := fun t _ => 0 < t ∧ t < (d:ℝ))).2 ht.2 y hy
    have D : Dt d d w ts ev' := ⟨hm, (ms_forall (p := fun t _ => 0 < t ∧ t < (d:ℝ))).1 rng, C.1, hw, by have := C.2; rw [acts_bT _ hm] at this; exact (run_bT (by omega)).1 this⟩
    have hp : (lst s e1 ++ lst t ev).Perm (lst ts ev') := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← ms_list, ← ms_list, ← ms_list, eM]
    have hM : ∀ y ∈ lst t ev, ¬ Wr d y.2 := lst_forall.2 ((ms_forall (p := fun _ e => ¬ Wr d e)).1 c3)
    refine (tor_pt hd D hp (lst_forall.2 c1) hM g0 b hΦ).trans (le_of_eq ?_)
    rw [up_eq _ _ ht.1]
    congr 1
    exact (weight_wL ..).symm
  refine st.trans ?_
  rw [J_mul mk]
  have z : J 0 d (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (tbox d d) .open_ []) (tbox d d) w w lam.timed)) ≤ SS P g b Φ (tbox d d) := by
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le lam unr le_rfl)
    rw [Zo_J, q1]; rfl
  have am : er ((lst s e1).map (ampL P g b)).prod ≤ ∏ i, κ (e1 i) := by
    rw [prodL g0]
    refine Finset.prod_le_prod' fun i _ => ?_
    simp only [κ]; rw [if_pos (wr_ring (ok i) (c1 i))]
    obtain ⟨x, o, a, b1, a', b', he, -⟩ := wr_move (ok i) (c1 i)
    refine ENNReal.ofReal_le_ofReal (ampL_le (R := {x, FH.nbr x o}) (y := (s i, e1 i)) g0 g1 hb ?_)
    have := ok i; dsimp only; rw [he] at this ⊢
    exact ⟨by simp, by simp, this.2⟩
  calc _ ≤ K * (∏ i, κ (e1 i)) * SS P g b Φ (tbox d d) := mul_le_mul' (mul_le_mul_left' am _) z
    _ = _ := by ring
/-- **opening a torus** -/
theorem tor_open {d : ℕ} (hd : 2 ≤ d) {P : Params} {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {b : Fin 3 → ℝ} (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) :
    FHG.Zper P g (Fld.of b) Φ d d ≤ er (Real.exp ((56 + 4224 * P.τ) * (d:ℝ) ^ 2)) * SS P g b Φ (tbox d d) := by
  have hτ := P.hτ
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have e0 := ce_nn hΦ
  unfold FHG.Zper FHG.ZT
  have x0 : edgeXT FHG.Graph.empty (Fld.of b).vec = 0 := Finset.sum_eq_zero fun e _ => Fin.elim0 e
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  rw [x0, c0, pow_zero, Real.exp_zero, mul_one, show FHG.er 1 = 1 from ENNReal.ofReal_one, one_mul]
  simp only [mul_one]
  refine (Finset.sum_le_sum fun w _ => tor_w hd g0 g1 hb hΦ (perW_red w)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, show Fintype.card Letter = 4 from rfl]
  have w4 : (((4 : ℕ) ^ (d * d) : ℕ) : ℝ≥0∞) ≤ er (Real.exp (4 * ((d * d : ℕ) : ℝ))) := by
    refine le_trans ?_ (pow16 (d * d)); push_cast; gcongr; norm_num
  have ql : (1:ℝ) ≤ (tbox d d).len := by simp only [tbox]; rw [if_pos (by omega)]; linarith
  have qd : (tbox d d).len = d := by simp only [tbox]; rw [if_pos (by omega)]
  have ba : ((bdC (tbox d d)).card : ℝ) ≤ 18 * (d:ℝ) ^ 2 := by
    refine (bdC_card ql).trans (le_of_eq ?_)
    unfold FH.B.bArea; rw [qd]; simp only [tbox]; ring
  have ea : ((BR.evs (ring (tbox d d))).card : ℝ) ≤ 2112 * d := by
    have h1 := (evs_card (ring (tbox d d))).trans (Nat.mul_le_mul_left 528 (ring_card (tbox d d)))
    have h2 : ((BR.evs (ring (tbox d d))).card : ℝ) ≤ ((528 * (2 * ((tbox d d).L1 + (tbox d d).L2)) : ℕ) : ℝ) := Nat.cast_le.2 h1
    refine h2.trans (le_of_eq ?_); simp only [tbox]; push_cast; ring
  calc _ ≤ er (Real.exp (4 * ((d * d : ℕ) : ℝ))) * (er (Real.exp ((2 * (bdC (tbox d d)).card + 64) * ε₀)) * SS P g b Φ (tbox d d) * er (Real.exp (2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0)))) := mul_le_mul_right' w4 _
    _ = er (Real.exp (4 * ((d * d : ℕ) : ℝ) + (2 * (bdC (tbox d d)).card + 64) * ε₀ + 2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0))) * SS P g b Φ (tbox d d) := by rw [← er_exp, ← er_exp]; ring
    _ ≤ _ := by
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      have m1 : (2 * ((bdC (tbox d d)).card : ℝ) + 64) * ε₀ ≤ 2 * (bdC (tbox d d)).card + 64 := mul_le_of_le_one_right (by positivity) hΦ.small
      have m2 : 2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0) ≤ 2 * P.τ * (2112 * d) * d := by rw [sub_zero]; gcongr
      push_cast; nlinarith
end FH.HX.Cu
#print axioms FH.HX.Cu.tor_open
