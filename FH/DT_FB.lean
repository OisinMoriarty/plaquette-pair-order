/-
FH.DT_FB: the bounds of D.10.3 survive the motion of the half-actions inside their dyadic intervals (l. 3297-3299): no half-action crosses a tile plane or another half-action of its face, gaps shrink by at most the factor 0.98,
and `q'` is replaced by `q'/2` (`fb_move`). No axioms, no `sorry`.
-/
import FH.DX_Torus
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH
variable {ι : Type}
/-- half-actions with label `(u, f, first coordinate of the foot)` at the times `ρ` -/
def mvA (U : ι → Unit1) (f : ι → Face) (c : ι → ℝ) (ρ : ι → ℝ) (i : ι) : Action := ⟨ρ i, U i, f i, (c i, ρ i), .half⟩
theorem tpl_coarse (Q : Box) {j J : ℕ} (h : j ≤ J) (k : ℕ) : tplane Q j k = tplane Q J (k * 2 ^ (J - j)) := by
  unfold tplane
  have e : (2 : ℝ) ^ J = 2 ^ j * 2 ^ (J - j) := by rw [← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp
structure Mov (P : Params) (q : ℝ) (Q : Box) (L : List ι) (f : ι → Face) (ρ ρ' : ι → ℝ) : Prop where
  q0 : 0 < q
  sp : ∀ i, (f i).temporal = false
  pl : ∀ i ∈ L, ∀ k ≤ 2 ^ lastLevel P.B Q.s, q ≤ |ρ i - tplane Q (lastLevel P.B Q.s) k|
  nr : ∀ i ∈ L, |ρ' i - ρ i| ≤ q / 2
  gp : ∀ i ∈ L, ∀ j ∈ L, ρ i < ρ j → 49 / 50 * (ρ j - ρ i) ≤ ρ' j - ρ' i
  nd : L.Pairwise fun i j => f i = f j → ρ i ≠ ρ j
section
variable {P : Params} {q : ℝ} {Q : Box} {L : List ι} {U : ι → Unit1} {f : ι → Face} {c ρ ρ' : ι → ℝ} (M : Mov P q Q L f ρ ρ')
include M
theorem Mov.lt {i j : ι} (hi : i ∈ L) (hj : j ∈ L) (h : ρ i < ρ j) : ρ' i < ρ' j := by have := M.gp i hi j hj h; nlinarith
theorem Mov.ivlt {i : ι} (hi : i ∈ L) {j k : ℕ} (hj : j ≤ lastLevel P.B Q.s) (hk : k < 2 ^ j) : ρ' i ∈ ivlt Q j k ↔ ρ i ∈ ivlt Q j k := by
  have key : ∀ k ≤ 2 ^ j, tplane Q j k ≤ ρ' i ↔ tplane Q j k ≤ ρ i := fun k hk => by
    rw [tpl_coarse Q hj k]
    have h1 := M.pl i hi (k * 2 ^ (lastLevel P.B Q.s - j)) (by
      calc _ ≤ 2 ^ j * 2 ^ (lastLevel P.B Q.s - j) := Nat.mul_le_mul_right _ hk
        _ = _ := by rw [← pow_add]; congr 1; omega)
    have h2 := abs_le.1 (M.nr i hi); have q0 := M.q0
    rcases le_abs.1 h1 with h | h <;> constructor <;> intro <;> linarith [h2.1, h2.2]
  unfold FH.ivlt
  rw [Set.mem_Ico, Set.mem_Ico, key k hk.le, ← not_le, ← not_le, key (k + 1) hk]
theorem Mov.reg {i : ι} (hi : i ∈ L) {T : Tile} (hT : T ∈ allTiles P.B Q) : ((mvA U f c ρ' i).f = T.f ∧ (mvA U f c ρ' i).foot ∈ T.region Q) ↔ ((mvA U f c ρ i).f = T.f ∧ (mvA U f c ρ i).foot ∈ T.region Q) := by
  refine and_congr_right fun h => ?_
  have h : f i = T.f := h
  obtain ⟨j, hj, hT⟩ := Finset.mem_biUnion.1 hT
  obtain ⟨⟨F, k1, k2⟩, hq, rfl⟩ := Finset.mem_image.1 hT
  simp only [Finset.mem_product, Finset.mem_range] at hq hj
  have sp := M.sp i
  have iv := M.ivlt hi (j := j) (k := k2) (by omega) hq.2.2
  rw [h] at sp
  show (c i, ρ' i) ∈ _ ↔ (c i, ρ i) ∈ _
  unfold Tile.region
  cases F <;> simp only [Face.temporal, Bool.true_eq_false] at sp <;> dsimp only <;> rw [Set.mem_prod, Set.mem_prod] <;> exact and_congr_right fun _ => iv
theorem Mov.theta {L0 : List ι} (hL : ∀ i ∈ L0, i ∈ L) (hf : ∀ i ∈ L0, ∀ j ∈ L0, f i = f j) (θ : ℝ) : ∃ θ', ∀ i ∈ L0, ρ' i < θ ↔ ρ i < θ' := by
  classical
  have inj : ∀ i ∈ L0, ∀ j ∈ L0, ρ j ≤ ρ i → ρ' j ≤ ρ' i := fun i hi j hj h => by
    rcases h.lt_or_eq with h | h
    · exact (M.lt (hL j hj) (hL i hi) h).le
    · by_cases e : i = j
      · rw [e]
      · exfalso
        have := List.Pairwise.forall_of_forall (R := fun i j => i ≠ j → f i = f j → ρ i ≠ ρ j) (l := L) (fun a b h n e r => h n.symm e.symm r.symm) (fun a _ h => absurd rfl h)
          (M.nd.imp (by intro a b h _; exact h)) (hL i hi) (hL j hj) e (hf i hi j hj)
        exact this h.symm
  by_cases h : ∃ i ∈ L0, θ ≤ ρ' i
  · obtain ⟨i0, h1, h2⟩ := (L0.toFinset.filter fun i => θ ≤ ρ' i).exists_min_image ρ (by obtain ⟨i, h, h'⟩ := h; exact ⟨i, by simp [h, h']⟩)
    simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
    refine ⟨ρ i0, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra h'; have := inj i hi i0 h1.1 (not_lt.1 h'); linarith [h1.2]
    · by_contra h'; have := h2 i ⟨hi, not_lt.1 h'⟩; linarith
  · push_neg at h
    refine ⟨(L0.map ρ).foldr max 0 + 1, fun i hi => ⟨fun _ => ?_, fun _ => h i hi⟩⟩
    have : ∀ l : List ι, i ∈ l → ρ i ≤ (l.map ρ).foldr max 0 := fun l => by
      induction l with
      | nil => intro h; simp at h
      | cons a l ih => intro h; rcases List.mem_cons.1 h with rfl | h <;> simp only [List.map_cons, List.foldr_cons] <;> [exact le_max_left _ _; exact (ih h).trans (le_max_right _ _)]
    linarith [this L0 hi]
omit M in
theorem sumDn_perm {l l' : List Action} (h : l.Perm l') : sumDn l = sumDn l' := (h.map _).sum_eq
omit M in
theorem sumDn_mv (l : List ι) : sumDn (l.map (mvA U f c ρ')) = sumDn (l.map (mvA U f c ρ)) := by unfold sumDn; rw [List.map_map, List.map_map]; rfl
variable {lam lam' : Record} (h1 : lam.acts.Perm (L.map (mvA U f c ρ))) (h2 : lam'.acts.Perm (L.map (mvA U f c ρ'))) (e1 : lam'.wlo = lam.wlo) (e2 : lam'.whi = lam.whi)
include h1 h2
open Classical in
theorem Mov.onT {T : Tile} (hT : T ∈ allTiles P.B Q) : ∃ L0 : List ι, L0.Sublist L ∧ (∀ i ∈ L0, f i = T.f) ∧ (onTile Q lam T).Perm (L0.map (mvA U f c ρ)) ∧ (onTile Q lam' T).Perm (L0.map (mvA U f c ρ')) := by
  refine ⟨L.filter fun i => decide ((mvA U f c ρ i).f = T.f ∧ (mvA U f c ρ i).foot ∈ T.region Q), List.filter_sublist, fun i hi => ?_, ?_, ?_⟩
  · have := (List.mem_filter.1 hi).2; simp only [decide_eq_true_eq] at this; exact this.1
  · unfold onTile; refine (h1.filter _).trans (List.Perm.of_eq ?_); rw [List.filter_map]; rfl
  · unfold onTile; refine (h2.filter _).trans (List.Perm.of_eq ?_); rw [List.filter_map]
    congr 1; refine List.filter_congr fun i hi => ?_
    exact decide_eq_decide.2 (M.reg hi hT)
include e1 e2
theorem Mov.flux {T : Tile} (hT : T ∈ allTiles P.B Q) : flux P Q lam' T = flux P Q lam T := by
  obtain ⟨L0, -, -, p1, p2⟩ := M.onT h1 h2 hT
  unfold FH.flux; rw [e1, e2, sumDn_perm p1, sumDn_perm p2, sumDn_mv]
theorem Mov.KP {T : Tile} (hT : T ∈ allTiles P.B Q) : KP Q lam' T = KP Q lam T := by
  obtain ⟨L0, -, -, p1, p2⟩ := M.onT h1 h2 hT
  unfold FH.KP; rw [p1.length_eq, p2.length_eq, List.length_map, List.length_map]
theorem Mov.bad {T : Tile} (hT : T ∈ allTiles P.B Q) {h : ℝ} (hb : Bad P h Q lam' T) : Bad P h Q lam T := by
  unfold Bad at hb ⊢
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht] at hb ⊢
    rwa [M.flux h1 h2 e1 e2 hT, e1, e2] at hb
  · rw [if_neg ht] at hb ⊢
    obtain ⟨L0, s0, f0, p1, p2⟩ := M.onT h1 h2 hT
    obtain ⟨θ, hb⟩ := hb
    obtain ⟨θ', hθ⟩ := M.theta (L0 := L0) (fun i hi => s0.subset hi) (fun i hi j hj => (f0 i hi).trans (f0 j hj).symm) θ
    refine ⟨θ', ?_⟩
    have a1 : sumDn ((onTile Q lam' T).filter fun a => decide (a.t < θ)) = sumDn ((onTile Q lam T).filter fun a => decide (a.t < θ')) := by
      rw [sumDn_perm (p1.filter _), sumDn_perm (p2.filter _), List.filter_map, List.filter_map, sumDn_mv]
      congr 2; exact List.filter_congr fun i hi => decide_eq_decide.2 (hθ i hi)
    have a2 : sumDn ((onTile Q lam' T).filter fun a => decide (θ ≤ a.t)) = sumDn ((onTile Q lam T).filter fun a => decide (θ' ≤ a.t)) := by
      rw [sumDn_perm (p1.filter _), sumDn_perm (p2.filter _), List.filter_map, List.filter_map, sumDn_mv]
      congr 2; exact List.filter_congr fun i hi => decide_eq_decide.2 (by simpa using not_congr (hθ i hi))
    rwa [a1, a2] at hb
omit e1 e2 h1 h2 M in
theorem gaps_perm {l l' : List ℝ} (h : l.Perm l') : gaps l = gaps l' := by
  have : l.mergeSort (fun a b => decide (a ≤ b)) = l'.mergeSort (fun a b => decide (a ≤ b)) := by
    haveI : IsAntisymm ℝ (fun x1 x2 => x1 ≤ x2) := ⟨fun _ _ => le_antisymm⟩
    refine List.eq_of_perm_of_sorted (r := (· ≤ ·)) ((List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)) ?_ ?_ <;> exact List.sorted_mergeSort' _ _
  unfold gaps; rw [this]
omit e1 e2 h1 h2 M in
theorem gaps_srt {l : List ℝ} (h : l.Pairwise (· ≤ ·)) : gaps l = (l.zip l.tail).map fun q => q.2 - q.1 := by
  unfold gaps; dsimp only; rw [List.mergeSort_of_sorted (h.imp fun h => by simpa using h)]
omit e1 e2 h1 h2 M in
theorem gap_chain {q : ℝ} (q0 : 0 < q) : ∀ l : List ι, (l.Pairwise fun i j => ρ i < ρ j ∧ 49 / 50 * (ρ j - ρ i) ≤ ρ' j - ρ' i) →
    ((((l.map ρ').zip (l.map ρ').tail).map fun p => p.2 - p.1).map fun g => logp (q / 2 / g)).sum ≤ ((((l.map ρ).zip (l.map ρ).tail).map fun p => p.2 - p.1).map fun g => logp (q / g)).sum
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    have ih := gap_chain q0 (b :: l) (List.pairwise_cons.1 h).2
    obtain ⟨h1, h2⟩ := (List.pairwise_cons.1 h).1 b List.mem_cons_self
    simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    unfold logp
    have g0 : 0 < ρ b - ρ a := by linarith
    have g1 : 0 < ρ' b - ρ' a := by nlinarith
    refine max_le_max le_rfl (Real.log_le_log (by positivity) ?_)
    rw [div_le_div_iff₀ g1 g0]; nlinarith
omit e1 e2 in
theorem Mov.gap (F : Face) : ((gaps ((lam'.acts.filter fun b => b.f = F).map (·.t))).map fun g => logp (q / 2 / g)).sum ≤ ((gaps ((lam.acts.filter fun b => b.f = F).map (·.t))).map fun g => logp (q / g)).sum := by
  classical
  set L0 := L.filter fun i => decide (f i = F) with hL0
  set L1 := L0.mergeSort fun i j => decide (ρ i ≤ ρ j) with hL1
  have p : L1.Perm L0 := List.mergeSort_perm _ _
  have g1 : ((lam.acts.filter fun b => b.f = F).map (·.t)).Perm (L1.map ρ) := by
    refine ((h1.filter _).map _).trans ?_
    rw [List.filter_map, List.map_map]; exact (p.symm.map ρ)
  have g2 : ((lam'.acts.filter fun b => b.f = F).map (·.t)).Perm (L1.map ρ') := by
    refine ((h2.filter _).map _).trans ?_
    rw [List.filter_map, List.map_map]; exact (p.symm.map ρ')
  have s0 : L1.Pairwise fun i j => ρ i ≤ ρ j := (List.sorted_mergeSort (le := fun i j : ι => decide (ρ i ≤ ρ j)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) L0).imp fun h => by simpa using h
  have n0 : L1.Pairwise fun i j => ρ i ≠ ρ j := by
    refine p.symm.pairwise ?_ fun h => h.symm
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj h => ?_) (M.nd.filter _)
    have a := (List.mem_filter.1 hi).2; have b := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at a b; exact h (a.trans b.symm)
  have s1 : L1.Pairwise fun i j => ρ i < ρ j ∧ 49 / 50 * (ρ j - ρ i) ≤ ρ' j - ρ' i := by
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj h => ?_) (s0.and n0)
    have lt := lt_of_le_of_ne h.1 h.2
    exact ⟨lt, M.gp i (List.mem_of_mem_filter (p.mem_iff.1 hi)) j (List.mem_of_mem_filter (p.mem_iff.1 hj)) lt⟩
  rw [gaps_perm g1, gaps_perm g2, gaps_srt (List.pairwise_map.2 s0), gaps_srt (List.pairwise_map.2 (s1.imp fun h => by nlinarith [h.1, h.2]))]
  exact gap_chain M.q0 L1 s1
/-- **the bounds with `q'/2` after the motion** -/
theorem Mov.fb {CH a : ℝ} {m : ℕ} (s0 : 0 ≤ Q.s) (h : FaceBounds P CH a m q Q lam) : FaceBounds P CH a m (q / 2) Q lam' := by
  classical
  have w0 : 0 ≤ (m : ℝ) := by positivity
  refine ⟨?_, fun T hT hb => h.bigbad T hT (M.bad h1 h2 e1 e2 hT hb), ?_, ?_, ?_, ?_, fun F => (M.gap h1 h2 F).trans (h.gap F)⟩
  · rw [Finset.sum_congr rfl fun T hT => by rw [M.flux h1 h2 e1 e2 hT]]; exact h.trace
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => ?_) h.badvol
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hT; exact Finset.mem_filter.2 ⟨a, M.bad h1 h2 e1 e2 a b⟩
    · unfold Tile.width; positivity
  · rw [Finset.sum_congr rfl fun T hT => by rw [M.KP h1 h2 e1 e2 (Finset.mem_filter.1 hT).1]]; exact h.t7
  · have : lam'.acts.length = lam.acts.length := by rw [h1.length_eq, h2.length_eq, List.length_map, List.length_map]
    rw [this]; exact h.cnt
  · intro b hb k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (h2.mem_iff.1 hb)
    have a1 := M.pl i hi k hk; have a2 := M.nr i hi
    show q / 2 ≤ |ρ' i - _|
    have := abs_sub_abs_le_abs_sub (ρ i - tplane Q (lastLevel P.B Q.s) k) (ρ' i - tplane Q (lastLevel P.B Q.s) k)
    rw [show ρ i - tplane Q (lastLevel P.B Q.s) k - (ρ' i - tplane Q (lastLevel P.B Q.s) k) = -(ρ' i - ρ i) by ring, abs_neg] at this
    linarith
end
end FH.DT
#print axioms FH.DT.Mov.fb
