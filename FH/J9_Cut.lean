/- The B.7(2) integrated cut retains a test of the complete
   core record including both end words and every crossing event. -/
import FH.J9_Items
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.HX.Cu.J9
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FH.HX.Cu.KQ (InB SC recP_str)

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
def retained (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (Q B0 : Box)
    (lam : Record) (φ : List Ev → Word → Word → ℝ≥0∞) {k : ℕ} (s : Fin k → ℝ)
    (e1 : Fin k → FreeEvent) : ℝ≥0∞ :=
  FH.HX.Sh.ind (∀ i, Kc B0 (s i) (e1 i)) *
    (FH.HX.Sh.ind (∀ i, (e1 i).ok Q.sites) * er ((lst s e1).map (ampL P g b)).prod) *
    ∑' c : Wd B0.sites, φ (lst s e1) c.1.1 c.1.2 *
      FHG.Zo P g b Φ .open_ B0 (recP B0 lam (lst s e1) c.1.1 c.1.2)

open Classical in
/-- **B.7(2), integrated** -/
theorem cut_int (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM}
    {lam : Record} (hU : InB Q lam) {C : ι → Record → Prop} (hcR : ∀ i ∈ I, ∀ (L : List Ev) (u v : Word), C i (recP (B i) lam L u v)) (he : FHGR.U.ExtOk e Q lam) {fTest : List Ev → ℝ≥0∞}
    {φ : List Ev → Word → Word → ℝ≥0∞} (reads : Reads (B i0) lam fTest φ) (hφ : ∀ (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => fTest (lst ts ev))
    {Cs : Finset Site} (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs) :
    FHG.ZoF P g b Φ e Q lam (fun fl => fTest (lst fl.2.1 fl.2.2)) ≤
      ∑' k : ℕ, ∑' e1 : Fin k → FreeEvent, ∫⁻ s in Sx Q.t0 Q.t1 k, (er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * er (Real.exp (2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0))) * ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SC P g b Φ (B i) (C i))) * retained P g b Φ Q (B i0) lam φ s e1 := by
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have hτ := P.hτ
  let W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞ := fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * fTest (lst ts ev)
  have mW : ∀ n ev, Measurable fun ts => W n ts ev := fun n ev => (FH.P.weight_meas hΦ.toPotOkM P g b Q e lam.wlo lam.whi lam.timed ev).mul (hφ n ev)
  have mG : MM (FH.HX.Sh.up W) := up_meas W mW
  have e0 : FHG.ZoF P g b Φ e Q lam (fun fl => fTest (lst fl.2.1 fl.2.2)) = J Q.t0 Q.t1 (FH.HX.Sh.up W) := by rw [J_up]; rfl
  have pK := Kc_meas (B i0)
  have pC := Cr_meas I B
  have nK : ∀ ev, MeasurableSet {t : ℝ | ¬ Kc (B i0) t ev} := fun ev => (pK ev).compl
  have nC : ∀ ev, MeasurableSet {t : ℝ | ¬ Cr I B t ev} := fun ev => (pC ev).compl
  rw [e0, shuffleT mG Q.t0 Q.t1 pK]
  set K := er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) with hK
  set A : ℝ := 2 * P.τ * (evs Cs).card with hA
  set R := ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SC P g b Φ (B i) (C i)) with hR
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ evs Cs then er (2 * P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er A := by
    rw [tsum_eq_sum (s := evs Cs) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the innermost integral
  have key : ∀ (k : ℕ) (e1 : Fin k → FreeEvent) (s1 : Fin k → ℝ), s1 ∈ Sx Q.t0 Q.t1 k → (∀ i, s1 i ∉ S) →
      FH.HX.Sh.ind (∀ i, Kc (B i0) (s1 i) (e1 i)) * J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + M)) ≤ (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R) * retained P g b Φ Q (B i0) lam φ s1 e1 := by
    intro k e1 s1 hs1 hS1
    by_cases c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)
    swap; · rw [ind_f c1, zero_mul]; exact zero_le _
    rw [ind_t c1, one_mul]
    unfold retained; rw [ind_t c1, one_mul]
    set X1 := FH.HX.Sh.ind (∀ i, (e1 i).ok Q.sites) * er ((lst s1 e1).map (ampL P g b)).prod with hX1
    set C0 := ∑' c : Wd (B i0).sites, φ (lst s1 e1) c.1.1 c.1.2 * FHG.Zo P g b Φ .open_ (B i0) (recP (B i0) lam (lst s1 e1) c.1.1 c.1.2) with hC0
    have mG1 : MM fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + M) := (mG.addl s1 e1).indmul (p := fun t ev => ¬ Kc (B i0) t ev) nK
    rw [shuffleT mG1 Q.t0 Q.t1 pC]
    set T := K * X1 * (C0 * R) with hT
    refine le_trans ?_ ((exp_sum κ hlt (by positivity) hκ T).trans (le_of_eq ?_))
    swap; · rw [hT]; ring
    refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e2 => ?_
    have fin : (S ∪ Set.range s1).Finite := D.cnt.union (Set.finite_range _)
    refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ m)).2 ((ne_ae' fin.countable).mono fun s2 h2 hs2 => ?_))
    by_cases c2 : ∀ i, Cr I B (s2 i) (e2 i)
    swap; · rw [ind_f c2, zero_mul]; exact zero_le _
    rw [ind_t c2, one_mul]
    by_cases c2' : ∀ i, ¬ Kc (B i0) (s2 i) (e2 i)
    swap
    · refine le_trans (le_of_eq ?_) (zero_le _)
      have : ∀ M : Multiset Ev, FH.HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * (FH.HX.Sh.ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + (ms s2 e2 + M))) = 0 := fun M => by
        rw [show FH.HX.Sh.ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) = 0 from ind_f fun h => c2' ((ms_forall (p := fun t ev => ¬ Kc (B i0) t ev)).1 fun x hx => h x (Multiset.mem_add.2 (Or.inl hx))), zero_mul, mul_zero]
      rw [J_congr this]; unfold J; simp
    -- the pieces
    let H : ι → Multiset Ev → ℝ≥0∞ := fun i M => ∑' c : Wd (B i).sites, gate i i0 φ (lst s1 e1) c.1.1 c.1.2 * FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) M
    have mH' : ∀ i (c : Wd (B i).sites), MM (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed)) := fun i c =>
      up_meas _ fun n ev => FH.P.weight_meas hΦ.toPotOkM P g b (B i) .open_ _ _ _ ev
    have mG' : ∀ i (c : Wd (B i).sites), MM
        (fun M => gate i i0 φ (lst s1 e1) c.1.1 c.1.2 *
          FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2
            (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) M) :=
      fun i c n ev => (mH' i c n ev).const_mul _
    have mH : ∀ i, MM (H i) := fun i n ev => Measurable.ennreal_tsum fun c => mG' i c n ev
    set X2 := FH.HX.Sh.ind (∀ i, (e2 i).ok Q.sites) * er ((lst s2 e2).map (ampL P g b)).prod with hX2
    have b1 : J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * (FH.HX.Sh.ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + (ms s2 e2 + M)))) ≤
        J Q.t0 Q.t1 (fun M => (K * X1 * X2) * (FH.HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) := by
      refine J_le (fin.union (Set.finite_range s2)).countable fun n t ev ht hS => ?_
      by_cases c3 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2
      swap; · rw [ind_f c3, zero_mul]; exact zero_le _
      have c3' : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by have := c3 x hx; unfold Cr at this; push_neg at this; exact this
      rw [ind_t c3, one_mul, ind_t c3', one_mul]
      refine (mul_le_of_le_one_left (zero_le _) (ind_le _)).trans ?_
      refine (J9.cut_ms D hi0 g0 hΦ hU he reads hs1.1 ?_ ?_ c1 (fun i => ⟨c2 i, c2' i⟩) ((ms_forall (p := fun t ev => ¬ Cr I B t ev)).1 c3)).trans (le_of_eq rfl)
      · rw [Multiset.map_add, Multiset.map_add]
        have n1 := ms_nodup (ev := e1) |>.2 hs1.1.injective
        have n2 := ms_nodup (ev := e2) |>.2 hs2.1.injective
        have n3 := ms_nodup (ev := ev) |>.2 ht.1.injective
        have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
          unfold ms at hr; rw [Multiset.map_map] at hr
          obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
        refine Multiset.nodup_add.2 ⟨n1, Multiset.nodup_add.2 ⟨n2, n3, ?_⟩, ?_⟩
        · refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
          obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
          exact hS j (Or.inr ⟨i, hj.symm⟩)
        · refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
          obtain ⟨i, rfl⟩ := me _ _ _ h3
          rcases Multiset.mem_add.1 h4 with h4 | h4
          · obtain ⟨j, hj⟩ := me _ _ _ h4; exact h2 j (Or.inr ⟨i, hj.symm⟩)
          · obtain ⟨j, hj⟩ := me _ _ _ h4; exact hS j (Or.inl (Or.inr ⟨i, hj.symm⟩))
      · intro y hy
        rcases Multiset.mem_add.1 hy with hy | hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(hs1.2 i).1, (hs1.2 i).2, hS1 i⟩) y hy
        rcases Multiset.mem_add.1 hy with hy | hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(hs2.2 i).1, (hs2.2 i).2, fun h => h2 i (Or.inl h)⟩) y hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl (Or.inl h))⟩) y hy
    refine b1.trans ?_
    have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
      rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
      exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
    rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
      J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
    have b2 : ∀ i ∈ I, J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ ∑' c : Wd (B i).sites, gate i i0 φ (lst s1 e1) c.1.1 c.1.2 * FHG.Zo P g b Φ .open_ (B i) (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2) := fun i hi => by
      refine (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := inP (B i)) (fun t ev h => h.2) (H i)).trans (le_of_eq ?_)
      rw [J_tsum (mG' i)]
      exact tsum_congr fun c => by rw [J_mul (mH' i c), Zo_J]; rfl
    have b3 : ∏ i ∈ I, J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ C0 * R := by
      rw [← Finset.mul_prod_erase I _ hi0]
      refine mul_le_mul' ((b2 i0 hi0).trans (le_of_eq ?_)) (Finset.prod_le_prod' fun i hi => (b2 i (Finset.mem_of_mem_erase hi)).trans ?_)
      · exact tsum_congr fun c => by rw [recP_app lam (lst_forall.2 c2')]; simp [gate]
      · refine le_trans (ENNReal.tsum_le_tsum fun c => ?_) (Wd_sum _ _)
        rw [gate, if_neg (Finset.mem_erase.1 hi).1, one_mul]
        exact le_iSup₂_of_le (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2) (hcR i (Finset.mem_of_mem_erase hi) _ _ _) le_rfl
    have b4 : X2 ≤ ∏ i, κ (e2 i) := by
      by_cases ok : ∀ i, (e2 i).ok Q.sites
      swap; · rw [hX2, ind_f ok, zero_mul]; exact zero_le _
      rw [hX2, ind_t ok, one_mul, prodL g0]
      refine Finset.prod_le_prod' fun i _ => ?_
      simp only [κ]
      rw [if_pos (hC (s2 i) (e2 i) (hs2.2 i).1 (hs2.2 i).2 (fun h => h2 i (Or.inl h)) (ok i) (c2 i))]
      exact ENNReal.ofReal_le_ofReal (ampL_le (y := (s2 i, e2 i)) g0 g1 hb (ok i))
    calc _ ≤ K * X1 * (∏ i, κ (e2 i)) * (C0 * R) := mul_le_mul' (mul_le_mul_left' b4 _) b3
      _ = _ := by rw [hT]; ring
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => ?_
  exact lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' D.cnt.countable).mono fun s h hs => key k e1 s hs h))

end FH.HX.Cu.J9
#print axioms FH.HX.Cu.J9.cut_int
