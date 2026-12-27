/-
FH.PF_C5: **Theorem C.5** (l. "Theorem C.5"): one stage of Part C leaves the representation (C5) unchanged (`C_5`), for every path model of the class `Mod6` with (C1) and the clauses `Md5`; hence all stages have the sum of stage 0 (`C_5_all`). No axioms, no `sorry`.
The hypotheses beyond `Start5` are properties of the model in finite volume: `Md5`.
-/
import FH.PF_S2
import FH.R6_C10
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.PB FH.R5 FH.R6 FH.BR Classical
/-- what Theorem C.5 uses of the path model besides `Mod6`: (C1), measures measurable in the marks and finite, equal records give equal histories off the cube, and the integral of `|w_y|` over all histories is bounded in the marks ((C2) for the whole volume, l. "By Lemma C.2 the integral over histories is at most e^{CV}") -/
structure Md5 (M : PM) (mG : MeasurableSpace (ML M)) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (ys : ℝ) : Prop where
  ev : Ev M mG g
  cut : CutR M g
  off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')
  wm : ∀ y, Measurable (M.w y)
  tot : ∀ y : Fld, ‖y‖ ≤ ys → ∃ K : ℝ≥0, ∀ G, ∫⁻ ω, ‖M.w y ω‖ₑ ∂M.mu g G ≤ K
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
theorem Md5.eo {ys : ℝ} (md : Md5 M mG g agree ys) {y : Fld} (hy : ‖y‖ ≤ ys) : ∃ K, EO mG g (fun ω _ => M.w y ω) K := by
  obtain ⟨K, h⟩ := md.tot y hy; exact ⟨K, (md.wm y).comp measurable_fst, h⟩
theorem EO.exp {E : M.Hist → ML M → ℂ} {K : ℝ≥0} (ev : Ev M mG g) (hE : EO mG g E K) {u : M.Hist → ML M → ℂ} (mu : Measurable fun p : M.Hist × ML M => u p.1 p.2) {b : ℝ} (hb : ∀ ω G, ‖u ω G‖ ≤ b) :
    EO mG g (fun ω G => E ω G * Complex.exp (u ω G)) (K * ⟨Real.exp b, (Real.exp_pos b).le⟩) :=
  EO.mul ev hE (Complex.measurable_exp.comp mu) fun ω G => (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hb ω G))
section one
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : Start5 mG ok agree c R₀ j U F)
  (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1))
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
include hc in
theorem dl0 (h1 : 1 ≤ R₀) (j : ℕ) : c.del R₀ j ≤ c.ys := del_mon hc h1 (Nat.zero_le j)
include hM hc th hk st h4 hy in
theorem V_facts : (∀ ω G, Summable fun a => ‖(VV).val a ω G y‖) ∧ (∀ ω G, ‖(VV).tot y ω G‖ ≤ Fintype.card M.Cell) ∧ Measurable fun p : M.Hist × ML M => (VV).tot y p.1 p.2 := by
  have cv := hc.v
  have h2 : 2 * (cV c).C4 ≤ R₀ := by have := th.h2; show 2 * (4374 * c.Cv) ≤ R₀; nlinarith
  have hv0 := Vok hM hc th hk st
  have hv : PotOkC agree (cV c) R₀ (j + 1) VV := hv0
  have h17 := V17 hM hc th hk st
  have ne := V_ne (U := U) (F := F) (j := j) hM hc th.h1
  exact ⟨fun ω G => val_sum (c := cV c) (cV_ok hc) th.h1 h17 hv ne hy ω G, fun ω G => tot_bd (c := cV c) (cV_ok hc) th.h1 h2 h17 hv ne hy ω G, tot_meas hM hv0 ne y⟩
include hM hc th hk st h4 hN hy in
theorem add_tot (ω : M.Hist) (G : ML M) : (U.add VV).tot y ω G = U.tot y ω G + (VV).tot y ω G := by
  have s1 := (val_sum hc th.h1 st.c17 st.pot hN (hy.trans (del_mon hc th.h1 (Nat.le_succ j))) ω G).of_norm
  have s2 := ((V_facts hM hc th hk st h4 hy).1 ω G).of_norm
  exact Summable.tsum_sum (f := fun a => (U.add VV).val a ω G y) s1 s2
include hM hc th hk st h4 hN hy in
theorem dn_new : (fun ω G => M.w y ω * Complex.exp ((U.add VV).tot y ω G)) = dn U VV y := funext fun ω => funext fun G => by
  unfold dn; rw [add_tot hM hc th hk st h4 hN hy, Complex.exp_add, mul_assoc]
include hM hc th st hN md hy in
theorem eoU : ∃ K, EO mG g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) K := by
  have hy' := hy.trans (del_mon hc th.h1 (Nat.le_succ j))
  obtain ⟨K, h⟩ := md.eo (hy.trans (dl0 hc th.h1 _))
  exact ⟨_, EO.exp md.ev h (tot_meas hM st.pot hN y) fun ω G => tot_bd hc th.h1 th.h2 st.c17 st.pot hN hy' ω G⟩
include hM hc th hk st h4 hN md hy in
theorem eoV : ∃ K, EO mG g (dn U VV y) K := by
  obtain ⟨K, h⟩ := eoU hM hc th st hN md hy
  obtain ⟨-, v2, v3⟩ := V_facts hM hc th hk st h4 hy
  exact ⟨_, EO.exp md.ev h v3 v2⟩
/-! ### changes of the index set -/
def e1 (R : ℝ) (W : ℕ) : I1 F R W → B0 F R W × Fin 3
  | .inl q => (.inl q, 0)
  | .inr (.inl a) => if h : Elig W (F.lab a) then (.inr (.inr ⟨a, h⟩), 0) else (.inr (.inl ⟨a, h⟩), 0)
  | .inr (.inr a) => (.inr (.inr a), 1)
theorem e1_inj (R : ℝ) (W : ℕ) : Function.Injective (e1 (F := F) R W) := by
  rintro (q | a | a) (q' | a' | a') h <;> unfold e1 at h <;> dsimp only at h <;> (try split_ifs at h) <;> simp_all
theorem e1_lab (R : ℝ) (W : ℕ) (c₀ : ℝ) (u : I1 F R W) : l1 U F R W c₀ (e1 R W u) = lI U c₀ u ∧ sB U F R W c₀ (e1 R W u).1 = tI U c₀ u := by
  rcases u with q | a | a
  · exact ⟨rfl, rfl⟩
  · unfold e1 tI tS; dsimp only
    by_cases h : Elig W (F.lab a)
    · rw [dif_pos h, if_pos (show Elig W (Particle.lab (F := F) (W := W) (.inl a)) from h)]; exact ⟨rfl, rfl⟩
    · rw [dif_neg h, if_neg (show ¬ Elig W (Particle.lab (F := F) (W := W) (.inl a)) from h)]; exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show _ = tS R W (F.lab a.1)
    unfold tS; rw [if_pos a.2]; rfl
theorem e1_out (R : ℝ) (W : ℕ) (c₀ : ℝ) (p : B0 F R W × Fin 3) (h : p ∉ Set.range (e1 (F := F) R W)) : l1 U F R W c₀ p = zl M g := by
  obtain ⟨q | a | a, k⟩ := p <;> unfold l1 <;> dsimp only
  · split_ifs with h0
    · subst h0; exact absurd ⟨.inl q, rfl⟩ h
    · rfl
  · split_ifs with h0
    · subst h0; exact absurd ⟨.inr (.inl a.1), by unfold e1; dsimp only; rw [dif_neg a.2]⟩ h
    · rfl
  · split_ifs with h0 h1
    · subst h0; exact absurd ⟨.inr (.inl a.1), by unfold e1; dsimp only; rw [dif_pos a.2]⟩ h
    · subst h1; exact absurd ⟨.inr (.inr a), rfl⟩ h
    · rfl
variable (U F) in
def e2 (R : ℝ) (W j : ℕ) (c₀ ε : ℝ) : (newFam U F R W j c₀ ε).ι → B0 F R W × Fin 3
  | .inl q => (.inl q, 0)
  | .inr (.inl a) => (.inr (.inl a), 0)
  | .inr (.inr (k, a)) => (.inr (.inr a), k)
theorem e2_inj (R : ℝ) (W j : ℕ) (c₀ ε : ℝ) : Function.Injective (e2 U F R W j c₀ ε) := by
  rintro (q | a | ⟨k, a⟩) (q' | a' | ⟨k', a'⟩) h <;> unfold e2 at h <;> dsimp only at h <;> simp_all
theorem e2_lab (R : ℝ) (W j : ℕ) (c₀ ε : ℝ) (u) : l2 U F R W j c₀ ε (e2 U F R W j c₀ ε u) = (newFam U F R W j c₀ ε).lab u ∧ sB U F R W c₀ (e2 U F R W j c₀ ε u).1 = ((newFam U F R W j c₀ ε).lab u).S := by
  rcases u with q | a | ⟨k, a⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show M.B _ _ = Label.S (if k = 0 then _ else if k = 1 then _ else _)
    split_ifs <;> rfl
theorem e2_out (R : ℝ) (W j : ℕ) (c₀ ε : ℝ) (p : B0 F R W × Fin 3) (h : p ∉ Set.range (e2 U F R W j c₀ ε)) : l2 U F R W j c₀ ε p = zl M g := by
  obtain ⟨q | a | a, k⟩ := p <;> unfold l2 <;> dsimp only
  · split_ifs with h0
    · subst h0; exact absurd ⟨.inl q, rfl⟩ h
    · rfl
  · split_ifs with h0
    · subst h0; exact absurd ⟨.inr (.inl a), rfl⟩ h
    · rfl
  · exact absurd ⟨.inr (.inr (k, a)), rfl⟩ h
include hM hc th st hy in
theorem F_LS : LS mG agree y F.lab := ⟨fun a => lo_a hM hc th st hy, sF hM hc th st⟩
include hM hc th hk st h4 hy in
theorem nF_LS : LS mG agree y (newFam U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)).lab := by
  refine ⟨n_lo hM hc th hk st h4 hy, ne_top_of_le_ne_top (l2_LS hM hc th hk st h4 hy).sA ?_⟩
  refine le_trans (le_of_eq (tsum_congr fun a => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective (e2_inj RR (2 ^ j) j c.c₀ (c.eps R₀ j)) _)
  dsimp only; rw [(e2_lab RR (2 ^ j) j c.c₀ (c.eps R₀ j) a).1]
include hM hc th hk st h4 hN md hy in
/-- **Theorem C.5** -/
theorem C_5 : Zrep (U.add VV) (newFam U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)) y = Zrep U F y := by
  obtain ⟨K, hE⟩ := eoU hM hc th st hN md hy
  obtain ⟨K', hE'⟩ := eoV hM hc th hk st h4 hN md hy
  have hE2 : EO mG g (fun ω G => M.w y ω * Complex.exp ((U.add VV).tot y ω G)) K' := by rw [dn_new hM hc th hk st h4 hN hy]; exact hE'
  rw [Zrep_eq md.ev hE2 (nF_LS hM hc th hk st h4 hy), Zrep_eq md.ev hE (F_LS hM hc th st hy), dn_new hM hc th hk st h4 hN hy, step1 hM hc th hk st md.ev hy hE' (F_LS hM hc th st hy), step2 hM hc th hk st md.ev hy hE',
    Zs_ext (e1 RR (2 ^ j)) (e1_inj _ _) (fun u => (e1_lab RR (2 ^ j) c.c₀ u).1) (T' := fun p => sB U F RR (2 ^ j) c.c₀ p.1) (fun u => (e1_lab RR (2 ^ j) c.c₀ u).2) (e1_out RR (2 ^ j) c.c₀),
    step3 hM hc th hk st h4 hN md.cut md.off md.ev hy hE',
    Zs_ext (e2 U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)) (e2_inj _ _ _ _ _) (fun u => (e2_lab RR (2 ^ j) j c.c₀ (c.eps R₀ j) u).1) (T' := fun p => sB U F RR (2 ^ j) c.c₀ p.1) (fun u => (e2_lab RR (2 ^ j) j c.c₀ (c.eps R₀ j) u).2) (e2_out RR (2 ^ j) j c.c₀ (c.eps R₀ j))]
end one
/-! ## all stages -/
theorem stage_ne (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) (F₀ : Fam M g) : ∀ k a, ((stage c R₀ F₀ k).1.sup a).Nonempty
  | 0, a => a.elim
  | k + 1, .inl a => stage_ne hM hc h1 F₀ k a
  | k + 1, .inr a => V_ne (U := (stage c R₀ F₀ k).1) (F := (stage c R₀ F₀ k).2) (j := k) hM hc h1 a
/-- **the representation (C5) at every stage has the value of stage 0**, for `|y| ≤ δ_{i}` -/
theorem C_5_all (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (md : Md5 M mG g agree c.ys) (F₀ : Fam M g) (i : ℕ) (hper : 200 * c.Rj R₀ i ≤ M.per)
    (hl : ∀ k ≤ i, LCr M ok g (c.Rj R₀ k) (stage c R₀ F₀ k).1 c.r₀ c.K c.Ccl c.ccl c.Clow) (pr : ∀ k ≤ i, Pre5 mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2) :
    ∀ k ≤ i + 1, ∀ y : Fld, ‖y‖ ≤ c.del R₀ k → Zrep (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 y = Zrep (Pot.zero M) F₀ y
  | 0, _, y, _ => rfl
  | k + 1, h, y, hy => by
    have p := pr k (by omega)
    have st : Start5 mG ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 :=
      ⟨(mul_le_mul_of_nonneg_left (Rj_mon hc th.h1 (by omega)) (by norm_num)).trans hper, hl k (by omega), p.lab, p.okm, p.pot, p.c17, p.B⟩
    exact (C_5 hM hc th hk st h4 (stage_ne hM hc th.h1 F₀ k) md hy).trans (C_5_all hM hc th hk h4 md F₀ i hper hl pr k (by omega) y (hy.trans (del_mon hc th.h1 (Nat.le_succ k))))
end FH.PF
#print axioms FH.PF.C_5
#print axioms FH.PF.C_5_all
