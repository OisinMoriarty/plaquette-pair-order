/-
FH.DT_One: **one history of the torus against the box with moved half-actions** (l. 3297): the weight on the torus is at most `(τ/2)^k e^{K + 4τ|μ|m²Σω}` times the weight of the internal moves with the data of the record at any
choice of the two half times, `K` the bound of the change of potential (`CutPot`: change of prefix C.11(d) and (A1) at the faces, Lemma B.7(1)). No axioms, no `sorry`.
-/
import FH.DT_Box
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.KQ
local notation "er" => ENNReal.ofReal
section
variable {m n k l : ℕ} (hm : 2 ≤ m) {y : Site × ℝ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent}
  {α β ω : Fin k → ℝ} (C : Cfg m y ts ev s e1 t e2 α β ω)
include hm C
/-- the two half-actions act at boundary sites of the box -/
theorem Cfg.bst (hm0 : 0 < m) (j : Fin k) : Box.bsite (cutBox m hm0 y) (mkE m y 0 0 (e1 j)).xhi ∧ Box.bsite (cutBox m hm0 y) (mkE m y 0 0 (e1 j)).xlo := by
  obtain ⟨x, o, a, b, a', b', e, hx, -, hn⟩ := C.k1 j
  rw [e]
  have h1 := mem_bxS.1 (lf_mem (p := y.1) hm0 x); have h2 := mem_bxS.1 (lf_mem (p := y.1) hm0 (nbr x o))
  have g : nbr (lf m y.1 x) o ∉ bxS m y.1 := fun h => hn (nb_lf hm0 h)
  -- the other site is on the opposite face
  have r : FHG.redT m (nbr x o) = FHG.redT m (nbr (lf m y.1 x) o) := red_nb hm0 (red_lf hm0 x).symm o
  show Box.bsite _ (lf m y.1 x) ∧ Box.bsite _ (lf m y.1 (nbr x o))
  unfold Box.bsite cutBox; dsimp only
  rw [mem_bxS] at g
  cases o
  · have e2 : (lf m y.1 x).2 = y.1.2 + m - 1 := by simp only [nbr, Bool.false_eq_true, if_false] at g; omega
    refine ⟨Or.inr (Or.inr (Or.inr e2)), Or.inr (Or.inr (Or.inl ?_))⟩
    refine uniqZ hm0 h2.2 ⟨le_rfl, by omega⟩ ?_
    have q := congrArg Prod.snd ((red_lf (p := y.1) hm0 (nbr x false)).trans r)
    refine q.trans ?_
    show (nbr (lf m y.1 x) false).2 % (m : ℤ) = _
    simp only [nbr, Bool.false_eq_true, if_false]; rw [e2, show y.1.2 + (m : ℤ) - 1 + 1 = y.1.2 + m by ring, Int.add_emod_right]
  · have e2 : (lf m y.1 x).1 = y.1.1 + m - 1 := by simp only [nbr, if_true] at g; omega
    refine ⟨Or.inr (Or.inl e2), Or.inl ?_⟩
    refine uniqZ hm0 h2.1 ⟨le_rfl, by omega⟩ ?_
    have q := congrArg Prod.fst ((red_lf (p := y.1) hm0 (nbr x true)).trans r)
    refine q.trans ?_
    show (nbr (lf m y.1 x) true).1 % (m : ℤ) = _
    simp only [nbr, if_true]; rw [e2, show y.1.1 + (m : ℤ) - 1 + 1 = y.1.1 + m by ring, Int.add_emod_right]
/-- **the potential without the terms at the boundary sites does not see the moved half-actions** -/
theorem Cfg.phi {S : State} (rd : ∀ X h h', AgreeOn X h h' → S.Φ X h = S.Φ X h') {w : Word} (D : Dt m m (wp m w) ts ev) (hm0 : 0 < m) {L : List Timed} (B : Bx m ev (bxS m y.1) L (psi m y ts ev s e1 α β))
    (hw : ∀ x, cutWord m y (tH w ts ev) x = wordAt (wp m w) (bT m ts ev) y.2 (FHG.redT m x)) :
    PhiDel S.Φ (cutBox m hm0 y) (boxH m y (tH w ts ev)) = PhiDel S.Φ (cutBox m hm0 y) ⟨cutWord m y (tH w ts ev), chron L⟩ := by
  classical
  have B0 := C.bx0 hm w
  have C0 := C.unm
  have B0' : Bx m ev (bxS m y.1) (boxH m y (tH w ts ev)).acts (psi m y ts ev s e1 (fun j => rr m y.2 (s j)) fun j => rr m y.2 (s j)) := B0.congr fun i x => by
    rcases C0.psi_abs i x with h | ⟨j, h, h'⟩
    · exact h.symm
    · exact (sub_eq_zero.1 (abs_nonpos_iff.1 h')).symm
  have n1 := bx_nice hm D B C.ne (fun i j x h => C.ord i j x x h) fun x _ => hw x
  have n0' := bx_nice hm D B0' C.ne (fun i j x h => C0.ord i j x x h) fun x _ => hw x
  have e0 : chron (boxH m y (tH w ts ev)).acts = (boxH m y (tH w ts ev)).acts := List.mergeSort_of_sorted ((chron_le _).imp fun h => by simpa using h)
  rw [e0] at n0'
  unfold PhiDel
  refine tsum_congr fun X => ?_
  split_ifs with h
  · refine rd X _ _ (agree n0' n1 fun z hz => ⟨rfl, fun q => ?_⟩)
    rw [mem_TV_chron]; show q ∈ TV (boxH m y (tH w ts ev)).acts z.1 ↔ _
    rw [B0.mem, B.mem]
    refine and_congr_right fun hx => exists_congr fun i => and_congr_right fun hi => ?_
    have : psi m y ts ev s e1 α β i z.1 = rr m y.2 (ts i) := by
      rcases C.cases i with ⟨j, h1, h2⟩ | ⟨j, h1, -⟩
      · exfalso
        obtain ⟨u, hu, hr, -⟩ := hi
        have hr' := (lf_eq hm0 hx).2 hr
        obtain ⟨b1, b2⟩ := C.bst hm hm0 j
        obtain ⟨x0, o, c, d, c', d', e, -⟩ := C.k1 j
        rw [← h2, e] at hu
        rw [e] at b1 b2
        simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact h.2 z hz (by rw [← hr']; exact b1)
        · exact h.2 z hz (by rw [← hr']; exact b2)
      · exact C.psi_t h1 _
    rw [this]
  · rfl
theorem Cfg.len : n = k + l := by have := C.perm.length_eq; simpa using this.symm
/-- **one history** -/
theorem Cfg.one_pt {S : State} (rd : ∀ X h h', AgreeOn X h h' → S.Φ X h = S.Φ X h') {P : Params} {Ψ : ℕ → History → ℝ} (hd : b₀ ∣ m) (hm0 : 0 < m) {w : Word} (hr : run (bT m ts ev) w = some w)
    {ℓ : List Ev} (hℓ : ℓ.Perm ((lst t e2).map (lfY m y))) (κ : Fin k → ℕ) {K : ℝ}
    (hP : Ψ m ⟨w, (tH w ts ev).timed m⟩ ≤ PhiDel S.Φ (cutBox m hm0 y) (boxH m y (tH w ts ev)) + K) :
    wT P Ψ m 0 w ev ts ≤ er ((P.τ / 2) ^ k * Real.exp (K + P.τ * |P.μ| * (4 * (m : ℝ) ^ 2 * ∑ j, ω j))) *
      wL P 0 0 (PhiDel S.Φ (cutBox m hm0 y)) (cutBox m hm0 y) (cutWord m y (tH w ts ev)) (cutWord m y (tH w ts ev)) ((mkR m y (cutWord m y (tH w ts ev)) s e1 κ).data α β).timed ℓ := by
  have D := dt_of hm0 C.mono C.rng C.mv hr
  have hw := cutWord_eq hm C.mono C.mv hr C.y0 C.y1
  have B := C.bx hm hℓ (cutWord m y (tH w ts ev)) κ
  have ph := C.phi hm rd D hm0 B hw
  have oc := occ_diff hm D C B fun x _ => hw x
  have τ0 := P.hτ
  unfold wT
  split_ifs
  swap; · exact zero_le _
  unfold wL
  dsimp only
  have ok : ∀ z ∈ ℓ, z.2.ok (cutBox m hm0 y).sites := fun z hz => by
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (hℓ.mem_iff.1 hz)
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz'
    exact lfE_ok hm0 (C.mvt j) (C.c2 j)
  rw [if_pos ⟨ok, _, bx_run hm D B C.ne (fun i j x h => C.ord i j x x h) fun x _ => hw x, fun _ _ => rfl⟩, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have am : (ℓ.map (ampL P 0 0)).prod = (P.τ / 2) ^ l := by
    have : ∀ z ∈ ℓ, ampL P 0 0 z = P.τ / 2 := fun z hz => by
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (hℓ.mem_iff.1 hz)
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz'
      obtain ⟨x, o, a, b, a', b', e, -⟩ := C.mvt j
      unfold ampL lfY; dsimp only; rw [e]; simp [lfE, amplitude, BR.mvE]
    rw [List.map_congr_left this, List.map_const', List.prod_replicate, hℓ.length_eq]; simp
  rw [am, occ_wp hm hd C.mono C.mv hr, show (P.τ / 2) ^ n = (P.τ / 2) ^ (k + l) from congrArg _ (C.len hm), pow_add]
  have s0 : ∑ i : Fin 3, (0 : V3_D) i * current P (cubeBox (m / b₀)) ev (∫ u in (0 : ℝ)..m, (count (bxS m (0, 0)) (wordAt (wp m w) (bT m ts ev) u) : ℝ)) i = 0 := by simp
  rw [s0]
  rw [ph] at hP
  have ob : occupation (cutBox m hm0 y) (cutWord m y (tH w ts ev)) (chron (((mkR m y (cutWord m y (tH w ts ev)) s e1 κ).data α β).timed ++ ℓ.map tmE)) =
    ∫ u in y.2..(y.2 + m), (count (bxS m y.1) (wordAt (cutWord m y (tH w ts ev)) (chron (bxl m y (cutWord m y (tH w ts ev)) s e1 κ α β ℓ)) u) : ℝ) := rfl
  rw [ob]
  set o1 := ∫ u in y.2..(y.2 + m), (count (bxS m y.1) (wordAt (cutWord m y (tH w ts ev)) (chron (bxl m y (cutWord m y (tH w ts ev)) s e1 κ α β ℓ)) u) : ℝ)
  set o0 := ∫ u in (0 : ℝ)..m, (count (bxS m (0, 0)) (wordAt (wp m w) (bT m ts ev) u) : ℝ)
  have hμ : P.τ * P.μ * o0 ≤ P.τ * P.μ * o1 + P.τ * |P.μ| * (4 * (m : ℝ) ^ 2 * ∑ j, ω j) := by
    have a1 : P.μ * (o0 - o1) ≤ |P.μ| * (4 * (m : ℝ) ^ 2 * ∑ j, ω j) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left oc (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left a1 τ0.le]
  have e0 : Real.exp (P.τ * P.μ * o0 + 0 + Ψ m ⟨w, (tH w ts ev).timed m⟩) ≤ Real.exp (K + P.τ * |P.μ| * (4 * (m : ℝ) ^ 2 * ∑ j, ω j)) *
      Real.exp (P.τ * P.μ * o1 + (0 : Fin 3 → ℝ) 2 * (o1 - P.ν * (cutBox m hm0 y).vol) + PhiDel S.Φ (cutBox m hm0 y) ⟨cutWord m y (tH w ts ev), chron (bxl m y (cutWord m y (tH w ts ev)) s e1 κ α β ℓ)⟩) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    simp only [Pi.zero_apply, zero_mul]; linarith
  calc _ ≤ (P.τ / 2) ^ k * (P.τ / 2) ^ l * (Real.exp (K + P.τ * |P.μ| * (4 * (m : ℝ) ^ 2 * ∑ j, ω j)) *
      Real.exp (P.τ * P.μ * o1 + (0 : Fin 3 → ℝ) 2 * (o1 - P.ν * (cutBox m hm0 y).vol) + PhiDel S.Φ (cutBox m hm0 y) ⟨cutWord m y (tH w ts ev), chron (bxl m y (cutWord m y (tH w ts ev)) s e1 κ α β ℓ)⟩)) := mul_le_mul_of_nonneg_left e0 (by positivity)
    _ = _ := by unfold bxl; ring
end
end FH.DT
#print axioms FH.DT.Cfg.one_pt
