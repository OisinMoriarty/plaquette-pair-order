/-
FH.KQ_Cut: **Lemma B.7(2) with any class of walls for the pieces.** The theorems `cut_pt`, `cut_ms`, `cut_int`, `cut_dv`, `tor_w`, `tor_open` of FH.HX_WV, HX_WX, HX_WY, HX_WZ, HX_WZR
use the width 16 of the outer strip only through `recP_unr`, `recT_unr`. Here the prescribed actions of the box may lie anywhere inside it (`InB`), and the piece `i` gets the supremum over a class `C i` that contains its
records (`SC`). The proofs are those of the originals, copied by script with these replacements. No axioms, no `sorry`.
-/
import FH.HX_WZR
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu.KQ
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
/-- the prescribed actions lie inside the box -/
def InB (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1
/-- supremum of the open kernel over a class of walls -/
def SC (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (B : Box) (C : Record → Prop) : ℝ≥0∞ := ⨆ (lam : Record) (_ : C lam), FHG.Zo P g b Φ .open_ B lam
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
/-- a piece gets walls of the same strip: `faceDepth` in the piece is at most that in the box, and a cut move has depth `0` -/
theorem recP_str {str : ℝ} (h0 : 0 ≤ str) (D : Dv I B Q S) {i} (hi : i ∈ I) {lam : Record} (hU : Unrestricted str Q lam) (L : List Ev) (u v : Word) : Unrestricted str (B i) (recP (B i) lam L u v) := by
  classical
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    obtain ⟨h2, h3, h4⟩ := of_decide_eq_true h2
    obtain ⟨-, -, -, f, hf⟩ := hU a h1
    refine ⟨h2, h3, h4, f, le_trans ?_ hf⟩
    obtain ⟨s1, s2, s3⟩ := D.sub i hi
    have ne1 : a.u.x ∈ Finset.Ico (B i).x1 ((B i).x1 + (B i).L1) ×ˢ Finset.Ico (B i).x2 ((B i).x2 + (B i).L2) := h2
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 ne1
    rw [Finset.mem_Ico] at p1 p2
    have c1 : ((B i).x1, (B i).x2) ∈ (B i).sites := Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    have c2 : ((B i).x1 + (B i).L1 - 1, (B i).x2 + (B i).L2 - 1) ∈ (B i).sites := Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    obtain ⟨q1, q2⟩ := Finset.mem_product.1 (s1 c1)
    obtain ⟨q3, q4⟩ := Finset.mem_product.1 (s1 c2)
    simp only [Finset.mem_Ico] at q1 q2 q3 q4
    have r1 : (Q.x1 : ℝ) ≤ (B i).x1 := by exact_mod_cast q1.1
    have r2 : (Q.x2 : ℝ) ≤ (B i).x2 := by exact_mod_cast q2.1
    have r3 : ((B i).x1 : ℝ) + (B i).L1 ≤ Q.x1 + Q.L1 := by
      have h : (B i).x1 + (B i).L1 ≤ Q.x1 + Q.L1 := by omega
      exact_mod_cast h
    have r4 : ((B i).x2 : ℝ) + (B i).L2 ≤ Q.x2 + Q.L2 := by
      have h : (B i).x2 + (B i).L2 ≤ Q.x2 + Q.L2 := by omega
      exact_mod_cast h
    cases f <;> simp only [faceDepth] <;> linarith
  · obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 h
    unfold hv1 at hy
    cases h' : y.2 with
    | pin => rw [h'] at hy; simp at hy
    | move x o p q p' q' =>
      rw [h'] at hy; dsimp only at hy
      have mm : ∀ x ∈ (B i).sites, (B i).x1 ≤ x.1 ∧ x.1 < (B i).x1 + (B i).L1 ∧ (B i).x2 ≤ x.2 ∧ x.2 < (B i).x2 + (B i).L2 := fun x hx => by
        obtain ⟨a1, a2⟩ := Finset.mem_product.1 hx
        rw [Finset.mem_Ico] at a1 a2; exact ⟨a1.1, a1.2, a2.1, a2.2⟩
      have mi : ∀ x : Site, (B i).x1 ≤ x.1 ∧ x.1 < (B i).x1 + (B i).L1 ∧ (B i).x2 ≤ x.2 ∧ x.2 < (B i).x2 + (B i).L2 → x ∈ (B i).sites := fun x h => Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨h.1, h.2.1⟩, Finset.mem_Ico.2 h.2.2⟩
      by_cases h1 : (B i).t0 < y.1 ∧ y.1 < (B i).t1
      swap; · rw [if_neg h1] at hy; simp at hy
      rw [if_pos h1] at hy
      by_cases h2 : x ∈ (B i).sites ∧ FH.nbr x o ∉ (B i).sites
      · rw [if_pos h2] at hy
        rw [List.mem_singleton.1 hy]
        refine ⟨h2.1, h1.1, h1.2, if o then .x1hi else .x2hi, ?_⟩
        have a1 := mm x h2.1
        have a2 := h2.2
        cases o
        · have : (B i).x2 + (B i).L2 ≤ x.2 + 1 := by by_contra hc; exact a2 (mi _ (by simp only [FH.nbr, Bool.false_eq_true, if_false]; omega))
          have : ((B i).x2 : ℝ) + (B i).L2 ≤ x.2 + 1 := by exact_mod_cast this
          simp only [Bool.false_eq_true, if_false, faceDepth]; linarith
        · have : (B i).x1 + (B i).L1 ≤ x.1 + 1 := by by_contra hc; exact a2 (mi _ (by simp only [FH.nbr, if_true]; omega))
          have : ((B i).x1 : ℝ) + (B i).L1 ≤ x.1 + 1 := by exact_mod_cast this
          simp only [if_true, faceDepth]; linarith
      · rw [if_neg h2] at hy
        by_cases h3 : x ∉ (B i).sites ∧ FH.nbr x o ∈ (B i).sites
        swap; · rw [if_neg h3] at hy; simp at hy
        rw [if_pos h3] at hy
        rw [List.mem_singleton.1 hy]
        refine ⟨h3.2, h1.1, h1.2, if o then .x1lo else .x2lo, ?_⟩
        have a1 := mm _ h3.2
        have a2 := h3.1
        cases o
        · simp only [FH.nbr, Bool.false_eq_true, if_false] at a1
          have : x.2 + 1 ≤ (B i).x2 := by by_contra hc; exact a2 (mi _ (by omega))
          have : (x.2 : ℝ) + 1 ≤ (B i).x2 := by exact_mod_cast this
          simp only [FH.nbr, Bool.false_eq_true, if_false, faceDepth]; push_cast; linarith
        · simp only [FH.nbr, if_true] at a1
          have : x.1 + 1 ≤ (B i).x1 := by by_contra hc; exact a2 (mi _ (by omega))
          have : (x.1 : ℝ) + 1 ≤ (B i).x1 := by exact_mod_cast this
          simp only [FH.nbr, if_true, faceDepth]; push_cast; linarith

open Classical in
/-- **the cut of one history** -/
theorem cut_pt (D : Dv I B Q S) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : InB Q lam)
    (he : FHGR.U.ExtOk e Q lam) {ℓ : List Ev} (hs : ℓ.Pairwise fun y z => y.1 < z.1) (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) {L : List Ev}
    (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (h0 : wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≠ 0) :
    ∃ u v : ι → Word, (∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e) ∧
      wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ ≤ ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * ENNReal.ofReal (L.map (ampL P g b)).prod *
        ∏ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i) (recP (B i) lam L (u i) (v i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) := by
  set l := chron (lam.timed ++ ℓ.map tmE) with hl
  have c : (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run l lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x := by
    by_contra h; apply h0; unfold wL; dsimp only; rw [if_neg h]
  obtain ⟨hok, v0, hr, hv⟩ := c
  have so := chron_so (lam.timed ++ ℓ.map tmE)
  let u : ι → Word := fun i => rst (B i).sites (wordAt lam.wlo l (B i).t0)
  let Fi : ι → List Timed := fun i => (ℓ.filter fun y => inP (B i) y.1 y.2).map tmE
  let li : ι → Word → List Timed := fun i v => chron ((recP (B i) lam L (u i) v).timed ++ Fi i)
  have liv : ∀ i v v', li i v = li i v' := fun i v v' => rfl
  have pd : ∀ {ℓ' : List Ev}, ℓ'.Sublist ℓ → (ℓ'.map tmE).Pairwise fun a b => a.t ≠ b.t := fun h => List.pairwise_map.2 ((hs.sublist h).imp fun h => h.ne)
  let Ml := ℓ.filter fun y => ¬ Cr I B y.1 y.2
  have pF : (ℓ.map tmE).Perm (L.map tmE ++ Ml.map tmE) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Cr I B y.1 y.2)) ℓ).symm.map tmE).trans ?_
    rw [List.map_append]
    refine (hL.symm.map tmE).append ?_
    simp only [Ml, decide_not]; exact List.Perm.refl _
  have pFi : ∀ i ∈ I, Fi i = (Ml.filter fun y => inP (B i) y.1 y.2).map tmE := fun i hi => by
    simp only [Fi, Ml]; rw [List.filter_filter]
    congr 1; refine List.filter_congr fun y _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun h' => h' i hi h⟩, fun h => h.1⟩
  have hL' : ∀ i ∈ I, ∀ y ∈ L, ¬ inP (B i) y.1 y.2 := fun i hi y hy => (of_decide_eq_true (List.mem_filter.1 (hL.mem_iff.1 hy)).2) i hi
  have hM : ∀ i ∈ I, ∀ y ∈ Ml, inP (B i) y.1 y.2 ∨ ((B i).t0 < y.1 ∧ y.1 < (B i).t1 → ∀ u ∈ y.2.units, u.x ∉ (B i).sites) := fun i hi y hy => by
    have h := of_decide_eq_true (List.mem_filter.1 hy).2
    unfold Cr at h; push_neg at h
    obtain ⟨j, hj, h⟩ := h
    by_cases hij : i = j
    · subst hij; exact Or.inl h
    · exact Or.inr fun ht u hu hx => hij (D.dis i hi j hj u.x y.1 hx ht (h.1 u hu) h.2)
  have hA : ∀ i ∈ I, ∀ v, ∀ x ∈ (B i).sites, alx x (li i v) = (alx x l).filter fun q => decide ((B i).t0 < q.1 ∧ q.1 < (B i).t1) := fun i hi v x hx =>
    al_piece hx (hL' i hi) (hM i hi) (u i) v pF (by rw [pFi i hi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist)
  have hO : ∀ i ∈ I, ∀ v, ∀ x, x ∉ (B i).sites → alx x (li i v) = [] := fun i hi v x hx => al_out (Ml := Ml) hx (u i) v (by rw [pFi i hi])
  have hu : ∀ i, ∀ x ∈ (B i).sites, u i x = wordAt lam.wlo l (B i).t0 x := fun i x hx => if_pos hx
  have hlt : ∀ i, (B i).t0 < (B i).t1 := fun i => by unfold Box.t1; linarith [(B i).hlen]
  have ex : ∀ i, ∃ V, i ∈ I → run (li i (u i)) (u i) = some V := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨V, hV⟩ := piece_run so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)); exact ⟨V, fun _ => hV⟩
    · exact ⟨u i, fun h => absurd h hi⟩
  choose V hV using ex
  have hVo : ∀ i ∈ I, ∀ x, x ∉ (B i).sites → V i x = .e := fun i hi x hx => by
    have := (run_ch _ _ _).1 (hV i hi) x
    rw [hO i hi (u i) x hx] at this
    have e : u i x = V i x := Option.some.inj this
    rw [← e]; exact if_neg hx
  refine ⟨u, V, fun i hi x hx => ⟨if_neg hx, hVo i hi x hx⟩, ?_⟩
  have hW : ∀ i ∈ I, ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 → wordAt (u i) (li i (V i)) t x = wordAt lam.wlo l t x := fun i hi x hx t h1 h2 =>
    piece_word so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hx h1.le h2
  have hocc := occ_split D lam.wlo l hW
  have hin : ∀ a ∈ l, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites := fun a ha => by
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := hU c hc
      exact ⟨h2, h3, fun u hu => by rw [List.mem_singleton.1 hu]; exact h1⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      refine ⟨(ht y hy).1, (ht y hy).2.1, fun u hu => ?_⟩
      have := hok y hy
      cases h' : y.2 with
      | move x o a b a' b' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl; exacts [this.1, this.2.1]
      | pin x a a' =>
        rw [h'] at this; simp only [tmE, h', FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rw [hu]; exact this.1
  obtain ⟨x1, x2⟩ := ext_agree he so hin hr hv
  have ph := phi_cut D hΦ (e := e) (h := ⟨lam.wlo, l⟩) (h' := fun i => ⟨u i, li i (V i)⟩) (fun i hi X hX => piece_agree so (chron_so _) hr (hlt i) (hu i) (hA i hi (u i)) (hO i hi (u i)) hX) x1 x2
  have a0 : ∀ y : Ev, 0 ≤ ampL P g b y := fun y => mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (a0 y) ih
  have wi : ∀ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (V i) (recP (B i) lam L (u i) (V i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) =
      ENNReal.ofReal (((ℓ.filter fun y => inP (B i) y.1 y.2).map (ampL P g b)).prod * Real.exp (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) +
        FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩)) := fun i hi => by
    unfold wL; dsimp only
    rw [if_pos ⟨fun y hy => ok_in (of_decide_eq_true (List.mem_filter.1 hy).2) (hok y (List.mem_filter.1 hy).1), V i, hV i hi, fun x _ => rfl⟩]
  rw [Finset.prod_congr rfl wi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (pr0 _) (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pr0 _))]
  unfold wL; dsimp only
  rw [if_pos ⟨hok, v0, hr, hv⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [split_prod D (ampL P g b) ℓ, (hL.map _).prod_eq, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hp := (abs_le.1 ph).2
  have E : P.τ * P.μ * occupation Q lam.wlo l + b 2 * (occupation Q lam.wlo l - P.ν * Q.vol) + FHG.PhiOnM Φ Q e [] ⟨lam.wlo, l⟩ ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) +
      ∑ i ∈ I, (P.τ * P.μ * occupation (B i) (u i) (li i (V i)) + b 2 * (occupation (B i) (u i) (li i (V i)) - P.ν * (B i).vol) + FHG.PhiOnM Φ (B i) .open_ [] ⟨u i, li i (V i)⟩) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, D.vol, ← hocc]
    linarith
  have E' := Real.exp_le_exp.2 E
  rw [Real.exp_add (2 * _)] at E'
  calc _ ≤ _ := mul_le_mul_of_nonneg_left E' (mul_nonneg (pr0 _) (Finset.prod_nonneg fun i _ => pr0 _))
    _ = _ := by rw [mul_mul_mul_comm]; congr 1; exact mul_comm _ _
open Classical in
/-- **the cut of one history, multisets** -/
theorem cut_ms (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : InB Q lam)
    (he : FHGR.U.ExtOk e Q lam) (φ : List Action → ℝ≥0∞) {k m n : ℕ} {s1 : Fin k → ℝ} {e1 : Fin k → FreeEvent} {s2 : Fin m → ℝ} {e2 : Fin m → FreeEvent} {t : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hs1 : StrictMono s1) (nd : ((ms s1 e1 + (ms s2 e2 + ms t ev)).map Prod.fst).Nodup) (ht : ∀ y ∈ ms s1 e1 + (ms s2 e2 + ms t ev), Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)) (c2 : ∀ i, Cr I B (s2 i) (e2 i) ∧ ¬ Kc (B i0) (s2 i) (e2 i)) (c3 : ∀ i, ¬ Cr I B (t i) (ev i)) :
    FH.HX.Sh.up (fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * φ (hv (B i0) (lst ts ev))) (ms s1 e1 + (ms s2 e2 + ms t ev)) ≤
      ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * (FH.HX.Sh.ind (∀ i, (e1 i).ok Q.sites) * ENNReal.ofReal ((lst s1 e1).map (ampL P g b)).prod * φ (hv (B i0) (lst s1 e1))) *
        (FH.HX.Sh.ind (∀ i, (e2 i).ok Q.sites) * ENNReal.ofReal ((lst s2 e2).map (ampL P g b)).prod) *
        ∏ i ∈ I, ∑' c : Wd (B i).sites, FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) ((ms t ev).filter fun y => inP (B i) y.1 y.2) := by
  obtain ⟨N, ts, ev', hm, eM⟩ := srt_ex nd
  have so := srt_ofFn ev' hm
  rw [← eM, up_eq _ _ hm]
  show weight P g b _ Q _ _ _ ts ev' * φ (hv (B i0) (lst ts ev')) ≤ _
  rw [weight_wL]
  set ℓ : List Ev := lst ts ev' with hℓ
  have eℓ : (ℓ : Multiset Ev) = ms s1 e1 + (ms s2 e2 + ms t ev) := by rw [← eM, ms_list]
  by_cases h0 : wL P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed ℓ = 0
  · rw [h0, zero_mul]; exact zero_le _
  have a1 : ∀ x ∈ ms s1 e1, Kc (B i0) x.1 x.2 := ms_forall.2 c1
  have a2 : ∀ x ∈ ms s2 e2, Cr I B x.1 x.2 ∧ ¬ Kc (B i0) x.1 x.2 := (ms_forall (p := fun t e => Cr I B t e ∧ ¬ Kc (B i0) t e)).2 c2
  have a3 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2 := (ms_forall (p := fun t e => ¬ Cr I B t e)).2 c3
  have hL : (lst s1 e1 ++ lst s2 e2).Perm (ℓ.filter fun y => Cr I B y.1 y.2) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← ms_list, ← ms_list, ← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 fun x hx => D.kc hi0 (a1 x hx),
      Multiset.filter_eq_self.2 fun x hx => (a2 x hx).1, Multiset.filter_eq_nil.2 a3, add_zero]
  have hK : ℓ.filter (fun y => Kc (B i0) y.1 y.2) = lst s1 e1 := by
    refine srt_uniq (so.filter _) (srt_ofFn e1 hs1) ?_
    rw [← Multiset.filter_coe, eℓ, ← ms_list, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 a1, Multiset.filter_eq_nil.2 fun x hx => (a2 x hx).2,
      Multiset.filter_eq_nil.2 fun x hx h => a3 x hx (D.kc hi0 h), add_zero, add_zero]
  have hP : ∀ i ∈ I, ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) = (ms t ev).filter fun y => inP (B i) y.1 y.2 := fun i hi => by
    rw [← Multiset.filter_coe, eℓ, Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.2 fun x hx h => D.kc hi0 (a1 x hx) i hi h, Multiset.filter_eq_nil.2 fun x hx h => (a2 x hx).1 i hi h, zero_add, zero_add]
  have ok : ∀ y ∈ ℓ, y.2.ok Q.sites := by
    by_contra h; apply h0; unfold wL; dsimp only; rw [if_neg fun h' => h h'.1]
  have mem : ∀ y ∈ lst s1 e1 ++ lst s2 e2, y ∈ ℓ := fun y hy => List.mem_of_mem_filter (hL.mem_iff.1 hy)
  have o1 : ∀ i, (e1 i).ok Q.sites := fun i => ok (s1 i, e1 i) (mem _ (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)))
  have o2 : ∀ i, (e2 i).ok Q.sites := fun i => ok (s2 i, e2 i) (mem _ (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)))
  obtain ⟨u, v, huv, H⟩ := KQ.cut_pt D hg hΦ hU he so (fun y hy => ht y (by rw [← eℓ]; exact hy)) hL h0
  have pr0 : ∀ ℓ' : List Ev, 0 ≤ (ℓ'.map (ampL P g b)).prod := fun ℓ' => by
    induction ℓ' with
    | nil => simp
    | cons y ℓ' ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le) ih
  rw [ind_t o1, ind_t o2, one_mul, one_mul, ← hv_filter, hK]
  refine (mul_le_mul_right' H _).trans ?_
  rw [List.map_append, List.prod_append, ENNReal.ofReal_mul (pr0 _)]
  have T : ∏ i ∈ I, wL P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i) (recP (B i) lam (lst s1 e1 ++ lst s2 e2) (u i) (v i)).timed (ℓ.filter fun y => inP (B i) y.1 y.2) ≤
      ∏ i ∈ I, ∑' c : Wd (B i).sites, FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) ((ms t ev).filter fun y => inP (B i) y.1 y.2) := by
    refine Finset.prod_le_prod' fun i hi => ?_
    rw [← hP i hi]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨(u i, v i), huv i hi⟩ : Wd (B i).sites))
    exact (up_wk _ _ _ _ _ _ _ _ (so.filter _)).symm
  refine (mul_le_mul_right' (mul_le_mul_left' T _) _).trans (le_of_eq ?_)
  ring
open Classical in
/-- **B.7(2), integrated** -/
theorem cut_int (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM}
    {lam : Record} (hU : InB Q lam) {C : ι → Record → Prop} (hcR : ∀ i ∈ I, ∀ (L : List Ev) (u v : Word), C i (recP (B i) lam L u v)) (he : FHGR.U.ExtOk e Q lam) (φ : List Action → ℝ≥0∞) (hφ : ∀ (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => φ (hv (B i0) (lst ts ev)))
    {Cs : Finset Site} (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs) :
    FHG.ZoF P g b Φ e Q lam (fun fl => φ (hv (B i0) (lst fl.2.1 fl.2.2))) ≤
      ∑' k : ℕ, ∑' e1 : Fin k → FreeEvent, ∫⁻ s in Sx Q.t0 Q.t1 k, (er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * er (Real.exp (2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0))) * ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SC P g b Φ (B i) (C i))) * coreF P g b Φ Q (B i0) lam φ s e1 := by
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have hτ := P.hτ
  let W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞ := fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * φ (hv (B i0) (lst ts ev))
  have mW : ∀ n ev, Measurable fun ts => W n ts ev := fun n ev => (FH.P.weight_meas hΦ.toPotOkM P g b Q e lam.wlo lam.whi lam.timed ev).mul (hφ n ev)
  have mG : MM (FH.HX.Sh.up W) := up_meas W mW
  have e0 : FHG.ZoF P g b Φ e Q lam (fun fl => φ (hv (B i0) (lst fl.2.1 fl.2.2))) = J Q.t0 Q.t1 (FH.HX.Sh.up W) := by rw [J_up]; rfl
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
      FH.HX.Sh.ind (∀ i, Kc (B i0) (s1 i) (e1 i)) * J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + M)) ≤ (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R) * coreF P g b Φ Q (B i0) lam φ s1 e1 := by
    intro k e1 s1 hs1 hS1
    by_cases c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)
    swap; · rw [ind_f c1, zero_mul]; exact zero_le _
    rw [ind_t c1, one_mul]
    unfold coreF; rw [ind_t c1, one_mul]
    set X1 := FH.HX.Sh.ind (∀ i, (e1 i).ok Q.sites) * er ((lst s1 e1).map (ampL P g b)).prod * φ (hv (B i0) (lst s1 e1)) with hX1
    set C0 := ∑' c : Wd (B i0).sites, FHG.Zo P g b Φ .open_ (B i0) (recP (B i0) lam (lst s1 e1) c.1.1 c.1.2) with hC0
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
    let H : ι → Multiset Ev → ℝ≥0∞ := fun i M => ∑' c : Wd (B i).sites, FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) M
    have mH' : ∀ i (c : Wd (B i).sites), MM (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed)) := fun i c =>
      up_meas _ fun n ev => FH.P.weight_meas hΦ.toPotOkM P g b (B i) .open_ _ _ _ ev
    have mH : ∀ i, MM (H i) := fun i n ev => Measurable.ennreal_tsum fun c => mH' i c n ev
    set X2 := FH.HX.Sh.ind (∀ i, (e2 i).ok Q.sites) * er ((lst s2 e2).map (ampL P g b)).prod with hX2
    have b1 : J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * (FH.HX.Sh.ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + (ms s2 e2 + M)))) ≤
        J Q.t0 Q.t1 (fun M => (K * X1 * X2) * (FH.HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) := by
      refine J_le (fin.union (Set.finite_range s2)).countable fun n t ev ht hS => ?_
      by_cases c3 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2
      swap; · rw [ind_f c3, zero_mul]; exact zero_le _
      have c3' : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by have := c3 x hx; unfold Cr at this; push_neg at this; exact this
      rw [ind_t c3, one_mul, ind_t c3', one_mul]
      refine (mul_le_of_le_one_left (zero_le _) (ind_le _)).trans ?_
      refine (KQ.cut_ms D hi0 g0 hΦ hU he φ hs1.1 ?_ ?_ c1 (fun i => ⟨c2 i, c2' i⟩) ((ms_forall (p := fun t ev => ¬ Cr I B t ev)).1 c3)).trans (le_of_eq rfl)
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
    have b2 : ∀ i ∈ I, J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ ∑' c : Wd (B i).sites, FHG.Zo P g b Φ .open_ (B i) (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2) := fun i hi => by
      refine (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := inP (B i)) (fun t ev h => h.2) (H i)).trans (le_of_eq ?_)
      rw [J_tsum (mH' i)]
      exact tsum_congr fun c => (Zo_J P g b Φ (B i) _).symm
    have b3 : ∏ i ∈ I, J Q.t0 Q.t1 (fun M => FH.HX.Sh.ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ C0 * R := by
      rw [← Finset.mul_prod_erase I _ hi0]
      refine mul_le_mul' ((b2 i0 hi0).trans (le_of_eq ?_)) (Finset.prod_le_prod' fun i hi => (b2 i (Finset.mem_of_mem_erase hi)).trans ?_)
      · exact tsum_congr fun c => by rw [recP_app lam (lst_forall.2 c2')]
      · refine le_trans (ENNReal.tsum_le_tsum fun c => ?_) (Wd_sum _ _)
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
open Classical in
/-- the kernel against the suprema of the pieces, for any division -/
theorem cut_dv {ι : Type} {I : Finset ι} {B : ι → Box} (Dd : Dv I B Q S) (hne : I.Nonempty) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ)
    {e : FHG.ExtM} {lam : Record} (hU : InB Q lam) {C : ι → Record → Prop} (hcR : ∀ i ∈ I, ∀ (L : List Ev) (u v : Word), C i (recP (B i) lam L u v)) (he : FHGR.U.ExtOk e Q lam) {Cs : Finset Site} (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) + 2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0) + 4 * (∑ i ∈ I, (B i).sites.card : ℕ) + 2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0))) *
      ∏ i ∈ I, SC P g b Φ (B i) (C i) := by
  obtain ⟨i0, hi0⟩ := hne
  have hτ := P.hτ
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have H := KQ.cut_int (P := P) Dd hi0 g0 g1 hb hΦ hU hcR he (fun _ => 1) (fun n ev => measurable_const) hC
  refine (le_of_eq rfl).trans (H.trans ?_)
  set K := er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) with hK
  set A : ℝ := 2 * P.τ * (evs Cs).card with hA
  set R := ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SC P g b Φ (B i) (C i)) with hR
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ evs Cs then er (2 * P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er A := by
    rw [tsum_eq_sum (s := evs Cs) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set T := K * er (Real.exp (A * (Q.t1 - Q.t0))) * R * (16 ^ (B i0).sites.card * SC P g b Φ (B i0) (C i0)) with hT
  refine le_trans ?_ ((exp_sum κ hlt (by positivity) hκ T).trans ?_)
  · refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => ?_
    refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' Dd.cnt.countable).mono fun s h hs => ?_))
    rw [hT, mul_assoc (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R)]
    refine mul_le_mul' (le_refl (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R)) ?_
    unfold coreF
    by_cases c1 : ∀ i, Kc (B i0) (s i) (e1 i)
    swap; · rw [ind_f c1, zero_mul, zero_mul]; exact zero_le _
    by_cases ok : ∀ i, (e1 i).ok Q.sites
    swap; · rw [ind_f ok, zero_mul, zero_mul, mul_zero, zero_mul]; exact zero_le _
    rw [ind_t c1, ind_t ok, one_mul, one_mul, mul_one, prodL g0, mul_comm]
    refine mul_le_mul' (le_trans (ENNReal.tsum_le_tsum fun c => ?_) (Wd_sum _ _)) (Finset.prod_le_prod' fun i _ => ?_)
    · exact le_iSup₂_of_le (recP (B i0) lam (lst s e1) c.1.1 c.1.2) (hcR i0 hi0 _ _ _) le_rfl
    · simp only [κ]
      rw [if_pos (hC (s i) (e1 i) (hs.2 i).1 (hs.2 i).2 (h i) (ok i) (Dd.kc hi0 (c1 i)))]
      exact ENNReal.ofReal_le_ofReal (ampL_le (y := (s i, e1 i)) g0 g1 hb (ok i))
  · have r : R * (16 ^ (B i0).sites.card * SC P g b Φ (B i0) (C i0)) = 16 ^ (∑ i ∈ I, (B i).sites.card) * ∏ i ∈ I, SC P g b Φ (B i) (C i) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase I _ hi0, mul_comm]
    rw [hT, mul_assoc _ R, r]
    have p16 := pow16 (∑ i ∈ I, (B i).sites.card)
    calc _ ≤ K * er (Real.exp (A * (Q.t1 - Q.t0))) * (er (Real.exp (4 * (∑ i ∈ I, (B i).sites.card : ℕ))) * ∏ i ∈ I, SC P g b Φ (B i) (C i)) * er (Real.exp (A * (Q.t1 - Q.t0))) := by gcongr
      _ = _ := by rw [← er_exp, ← er_exp, ← er_exp]; ring
section torus
open FHG hiding PotOkM
theorem recT_str {str : ℝ} (h0 : 0 ≤ str) {d : ℕ} (hd : 2 ≤ d) (w : Word) {L : List Ev} (h : ∀ y ∈ L, okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) : Unrestricted str (tbox d d) (recT d w L) := by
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
  · refine ⟨hx, t0, by rw [q1]; exact t1, if o then .x1hi else .x2hi, ?_⟩
    cases o
    · have : (d:ℤ) ≤ x.2 + 1 := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      have : (d:ℝ) ≤ x.2 + 1 := by exact_mod_cast this
      simp only [Bool.false_eq_true, if_false, faceDepth, tbox, Int.cast_zero]; linarith
    · have : (d:ℤ) ≤ x.1 + 1 := by simp only [FH.nbr, if_true] at hn'; omega
      have : (d:ℝ) ≤ x.1 + 1 := by exact_mod_cast this
      simp only [if_true, faceDepth, tbox, Int.cast_zero]; linarith
  · refine ⟨rb, t0, by rw [q1]; exact t1, if o then .x1lo else .x2lo, ?_⟩
    cases o
    · have : x.2 + 1 = d := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this, h0]
    · have : x.1 + 1 = d := by simp only [FH.nbr, if_true] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this, h0]

set_option maxHeartbeats 1000000 in
/-- the sum over one word -/
theorem tor_w {d : ℕ} (hd : 2 ≤ d) {C : Record → Prop} (hR : ∀ (w : Word) (L : List Ev), (∀ y ∈ L, FHG.okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) → C (recT d w L)) {P : Params} {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {b : Fin 3 → ℝ} (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {w : Word} (hw : ∀ x, w (redT d x) = w x) :
    ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (tbox d d) n, weightT P g (Fld.of b) Φ (FH.P.TH d d w ts ev) ≤
      er (Real.exp ((2 * (bdC (tbox d d)).card + 64) * ε₀)) * SC P g b Φ (tbox d d) C * er (Real.exp (2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0))) := by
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
  refine le_trans ?_ (exp_sum κ hd0 (by positivity) hκ (K * SC P g b Φ (tbox d d) C))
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
  have unr : C lam := hR w _ (lst_forall.2 fun i => ⟨ok i, c1 i, hs.2 i⟩)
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
  have z : J 0 d (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (tbox d d) .open_ []) (tbox d d) w w lam.timed)) ≤ SC P g b Φ (tbox d d) C := by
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
  calc _ ≤ K * (∏ i, κ (e1 i)) * SC P g b Φ (tbox d d) C := mul_le_mul' (mul_le_mul_left' am _) z
    _ = _ := by ring
/-- **opening a torus** -/
theorem tor_open {d : ℕ} (hd : 2 ≤ d) {C : Record → Prop} (hR : ∀ (w : Word) (L : List Ev), (∀ y ∈ L, FHG.okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) → C (recT d w L)) {P : Params} {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {b : Fin 3 → ℝ} (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) :
    FHG.Zper P g (Fld.of b) Φ d d ≤ er (Real.exp ((56 + 4224 * P.τ) * (d:ℝ) ^ 2)) * SC P g b Φ (tbox d d) C := by
  have hτ := P.hτ
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have e0 := ce_nn hΦ
  unfold FHG.Zper FHG.ZT
  have x0 : edgeXT FHG.Graph.empty (Fld.of b).vec = 0 := Finset.sum_eq_zero fun e _ => Fin.elim0 e
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  rw [x0, c0, pow_zero, Real.exp_zero, mul_one, show FHG.er 1 = 1 from ENNReal.ofReal_one, one_mul]
  simp only [mul_one]
  refine (Finset.sum_le_sum fun w _ => KQ.tor_w hd hR g0 g1 hb hΦ (perW_red w)).trans ?_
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
  calc _ ≤ er (Real.exp (4 * ((d * d : ℕ) : ℝ))) * (er (Real.exp ((2 * (bdC (tbox d d)).card + 64) * ε₀)) * SC P g b Φ (tbox d d) C * er (Real.exp (2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0)))) := mul_le_mul_right' w4 _
    _ = er (Real.exp (4 * ((d * d : ℕ) : ℝ) + (2 * (bdC (tbox d d)).card + 64) * ε₀ + 2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0))) * SC P g b Φ (tbox d d) C := by rw [← er_exp, ← er_exp]; ring
    _ ≤ _ := by
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      have m1 : (2 * ((bdC (tbox d d)).card : ℝ) + 64) * ε₀ ≤ 2 * (bdC (tbox d d)).card + 64 := mul_le_of_le_one_right (by positivity) hΦ.small
      have m2 : 2 * P.τ * (BR.evs (ring (tbox d d))).card * (d - 0) ≤ 2 * P.τ * (2112 * d) * d := by rw [sub_zero]; gcongr
      push_cast; nlinarith
end torus
end FH.HX.Cu.KQ
#print axioms FH.HX.Cu.KQ.cut_dv
#print axioms FH.HX.Cu.KQ.tor_open
