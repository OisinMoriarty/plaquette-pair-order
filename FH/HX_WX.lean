/-
FH.HX_WX: the cut of one history in terms of multisets of labelled times (`cut_ms`), the form that the shuffle needs. No axioms, no `sorry`.
-/
import FH.HX_WV
import FH.HX_WP
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
abbrev Srt {E : Type} (ℓ : List (ℝ × E)) : Prop := ℓ.Pairwise fun y z => y.1 < z.1
section srt
variable {E : Type}
theorem srt_ofFn {n : ℕ} {ts : Fin n → ℝ} (ev : Fin n → E) (h : StrictMono ts) : Srt (List.ofFn fun i => (ts i, ev i)) := by
  rw [Srt, List.pairwise_ofFn]; exact fun i j hij => h hij
theorem srt_ex {M : Multiset (ℝ × E)} (h : (M.map Prod.fst).Nodup) : ∃ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → E), StrictMono ts ∧ ms ts ev = M := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  have e : ms (fun i : Fin l.length => (l.get i).1) (fun i => (l.get i).2) + ms (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → E) = (l : Multiset (ℝ × E)) := by
    rw [ms_list, ms_list]; simp
  have := merge_ex (fun i : Fin l.length => (l.get i).1) (fun i => (l.get i).2) (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → E) (by rw [e]; exact h)
  rw [e] at this; exact this
theorem srt_get (ℓ : List (ℝ × E)) (h : Srt ℓ) : ∃ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → E), StrictMono ts ∧ ℓ = List.ofFn fun i => (ts i, ev i) :=
  ⟨ℓ.length, fun i => (ℓ.get i).1, fun i => (ℓ.get i).2, fun i j hij => List.pairwise_iff_get.1 h i j hij, (List.ofFn_get ℓ).symm⟩
theorem srt_uniq {ℓ ℓ' : List (ℝ × E)} (h : Srt ℓ) (h' : Srt ℓ') (e : (ℓ : Multiset (ℝ × E)) = ℓ') : ℓ = ℓ' := by
  obtain ⟨n, ts, ev, a, rfl⟩ := srt_get ℓ h
  obtain ⟨n', ts', ev', a', rfl⟩ := srt_get ℓ' h'
  rw [← ms_list, ← ms_list] at e
  obtain ⟨q, e1, e2⟩ := ms_uniq a a' e
  subst q; rw [e1, e2]; rfl
end srt
/-- the weight as a function of ordered lists -/
def Wk (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ := weight P g b Ψ Q w w' pres ts ev
theorem up_wk (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) {ℓ : List Ev} (h : Srt ℓ) : FH.HX.Sh.up (Wk P g b Ψ Q w w' pres) (ℓ : Multiset Ev) = wL P g b Ψ Q w w' pres ℓ := by
  obtain ⟨n, ts, ev, a, rfl⟩ := srt_get ℓ h
  rw [← ms_list, up_eq _ _ a]; exact weight_wL ..
/-- words with letter `e` outside `R`, at the two ends -/
abbrev Wd (R : Finset Site) := {w : Word × Word // ∀ x, x ∉ R → w.1 x = .e ∧ w.2 x = .e}
/-- the event gives a half-action on `B` -/
def Kc (B : Box) (t : ℝ) (e : FreeEvent) : Prop := hv1 B (t, e) ≠ []
theorem Kc.cross {B : Box} {t : ℝ} {e : FreeEvent} (h : Kc B t e) : (B.t0 < t ∧ t < B.t1) ∧ ∃ x o a b a' b', e = .move x o a b a' b' ∧ ¬ (x ∈ B.sites ↔ FH.nbr x o ∈ B.sites) := by
  unfold Kc hv1 at h
  cases e with
  | pin => simp at h
  | move x o a b a' b' =>
    dsimp only at h
    by_cases h1 : B.t0 < t ∧ t < B.t1
    · rw [if_pos h1] at h
      refine ⟨h1, x, o, a, b, a', b', rfl, fun hi => ?_⟩
      rw [if_neg fun h2 => h2.2 (hi.1 h2.1), if_neg fun h3 => h3.1 (hi.2 h3.2)] at h
      exact h rfl
    · rw [if_neg h1] at h; exact absurd rfl h
theorem Kc.of {B : Box} {t : ℝ} {x o a b a' b'} (h1 : B.t0 < t ∧ t < B.t1) (h : ¬ (x ∈ B.sites ↔ FH.nbr x o ∈ B.sites)) : Kc B t (.move x o a b a' b') := by
  unfold Kc hv1; dsimp only; rw [if_pos h1]
  by_cases h2 : x ∈ B.sites
  · rw [if_pos ⟨h2, fun h3 => h ⟨fun _ => h3, fun _ => h2⟩⟩]; exact List.cons_ne_nil _ _
  · rw [if_neg fun h' => h2 h'.1, if_pos ⟨h2, by by_contra h3; exact h ⟨fun h' => absurd h' h2, fun h' => absurd h' h3⟩⟩]; exact List.cons_ne_nil _ _
open Classical in
theorem hv_filter (B : Box) (ℓ : List Ev) : hv B (ℓ.filter fun y => Kc B y.1 y.2) = hv B ℓ := by
  induction ℓ with
  | nil => rfl
  | cons y ℓ ih =>
    by_cases h : Kc B y.1 y.2
    · rw [List.filter_cons_of_pos (by simpa using h)]
      show hv1 B y ++ hv B _ = hv1 B y ++ hv B ℓ; rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using h), ih]
      show _ = hv1 B y ++ hv B ℓ
      rw [not_not.1 h]; rfl
theorem hv_app (B : Box) (ℓ ℓ' : List Ev) : hv B (ℓ ++ ℓ') = hv B ℓ ++ hv B ℓ' := List.flatMap_append ..
theorem hv_nil {B : Box} {ℓ : List Ev} (h : ∀ y ∈ ℓ, ¬ Kc B y.1 y.2) : hv B ℓ = [] := List.flatMap_eq_nil_iff.2 fun y hy => not_not.1 (h y hy)
theorem recP_app {B : Box} (lam : Record) {L L' : List Ev} (h : ∀ y ∈ L', ¬ Kc B y.1 y.2) (u v : Word) : recP B lam (L ++ L') u v = recP B lam L u v := by
  unfold recP; rw [hv_app, hv_nil h, List.append_nil]
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
theorem Dv.kc (D : Dv I B Q S) {i0} (h0 : i0 ∈ I) {t e} (h : Kc (B i0) t e) : Cr I B t e := by
  obtain ⟨ht, x, o, a, b, a', b', rfl, hn⟩ := h.cross
  intro i hi hin
  have h1 := hin.1 ⟨x, a, a'⟩ (by simp [FreeEvent.units]); have h2 := hin.1 ⟨FH.nbr x o, b, b'⟩ (by simp [FreeEvent.units])
  apply hn
  exact ⟨fun h => by rw [D.dis i0 h0 i hi x t h ht h1 hin.2]; exact h2, fun h => by rw [D.dis i0 h0 i hi _ t h ht h2 hin.2]; exact h1⟩
/-- list of a labelled family -/
abbrev lst {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Ev := List.ofFn fun i => (ts i, ev i)
theorem lst_forall {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {p : Ev → Prop} : (∀ y ∈ lst ts ev, p y) ↔ ∀ i, p (ts i, ev i) := by
  simp only [lst, List.mem_ofFn', Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
open Classical in
/-- **the cut of one history, multisets** -/
theorem cut_ms (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (hg : 0 ≤ g) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM} {lam : Record} (hU : FHG.Unrestr Q lam)
    (he : FHGR.U.ExtOk e Q lam) (φ : List Action → ℝ≥0∞) {k m n : ℕ} {s1 : Fin k → ℝ} {e1 : Fin k → FreeEvent} {s2 : Fin m → ℝ} {e2 : Fin m → FreeEvent} {t : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hs1 : StrictMono s1) (nd : ((ms s1 e1 + (ms s2 e2 + ms t ev)).map Prod.fst).Nodup) (ht : ∀ y ∈ ms s1 e1 + (ms s2 e2 + ms t ev), Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)) (c2 : ∀ i, Cr I B (s2 i) (e2 i) ∧ ¬ Kc (B i0) (s2 i) (e2 i)) (c3 : ∀ i, ¬ Cr I B (t i) (ev i)) :
    FH.HX.Sh.up (fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * φ (hv (B i0) (lst ts ev))) (ms s1 e1 + (ms s2 e2 + ms t ev)) ≤
      ENNReal.ofReal (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * (ind (∀ i, (e1 i).ok Q.sites) * ENNReal.ofReal ((lst s1 e1).map (ampL P g b)).prod * φ (hv (B i0) (lst s1 e1))) *
        (ind (∀ i, (e2 i).ok Q.sites) * ENNReal.ofReal ((lst s2 e2).map (ampL P g b)).prod) *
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
  obtain ⟨u, v, huv, H⟩ := cut_pt D hg hΦ hU he so (fun y hy => ht y (by rw [← eℓ]; exact hy)) hL h0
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
end FH.HX.Cu
#print axioms FH.HX.Cu.cut_ms
