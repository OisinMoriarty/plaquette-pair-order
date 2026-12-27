/-
FH.Q_Data: the integers of one step of Operation A. Exact balance of the eight children (Lemma D.6(1), tentative values: centred transfer zero, i.e. `ν|P|` in time direction) and splitting down to the elementary tiles
(Lemma D.6(3)). The anchors are at most `(1 + 24 · bound of a quarter-face flux)/(s/2)²`. No axioms, no `sorry`.
-/
import FH.Q_Word
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Q : Box} {lam : Record} {P : Params}
def dE (d : Fin 2) : Fin 3 := if d = 0 then 0 else 1
def lE (e : LE) : E12 := (dE e.1, e.2)
/-- outer lateral faces and outer temporal face of a child -/
def fx (v : V8) : Face := if v.1 = 0 then .x1lo else .x1hi
def fy (v : V8) : Face := if v.2.1 = 0 then .x2lo else .x2hi
def ft (v : V8) : Face := if v.2.2 = 0 then .tlo else .thi
theorem root_sites (h : Big Q) (v : V8) (f : Face) (hf : f.temporal = true) : (⟨f, 0, 0, 0⟩ : Tile).sites (ch Q v) = (ch Q v).sites := by
  classical
  unfold Tile.sites
  exact Finset.filter_eq_self.2 fun x hx => site_root f hf x hx
/-- the sites of a raw temporal tile -/
theorem emb_sites (h : Big Q) (v : V8) {T : Tile} (hf : T.f.temporal = true) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) : (emb v T).sites Q = T.sites (ch Q v) := by
  classical
  unfold Tile.sites; rw [emb_region h v h1 h2]
  ext x; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h3⟩
    refine ⟨?_, h3⟩
    have h4 := tile_sub (ch_lat h v) T.f T.j T.k1 T.k2 h1 h2 h3
    obtain ⟨f, j, a, b⟩ := T
    cases f <;> simp [Face.temporal] at hf <;>
    · simp only [Tile.region, ivl1, ivl2, xplane, if_true, zero_add, one_ne_zero, if_false, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt] at h4
      rw [mem_s]; exact h4
  · rintro ⟨h3, h4⟩; exact ⟨((two h).D.sub v (Finset.mem_univ _)).1 h3, h4⟩
theorem no_tem (hR : Rok Q lam) {T : Tile} (hf : T.f.temporal = true) : onTile Q lam T = [] := by
  classical
  unfold onTile
  refine List.filter_eq_nil_iff.2 fun a ha => ?_
  simp only [decide_eq_true_eq]; rintro ⟨h1, -⟩
  have := hR.tem ha; rw [h1, hf] at this; simp at this
/-- **the demand of a child is minus the centred flux through its three outer quarter faces** -/
theorem dem_flux (h : Big Q) (hR : Rok Q lam) (v : V8) : (dem Q lam v : ℝ) - (if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card)) =
    -(flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩) + flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩) + flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩)) := by
  classical
  have one : (0 : ℕ) < 2 ^ 0 := by norm_num
  have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
  have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
  have lx : (fx v).temporal = false := by unfold fx; split_ifs <;> rfl
  have ly : (fy v).temporal = false := by unfold fy; split_ifs <;> rfl
  have lt : (ft v).temporal = true := by unfold ft; split_ifs <;> rfl
  have ne : fx v ≠ fy v := by unfold fx fy; split_ifs <;> simp
  have key : ∀ f, tch v f → sumDn (onTile Q lam (emb v ⟨f, 0, 0, 0⟩)) = ((inh Q lam v).map fun a => if a.f = f then a.u.dn else 0).sum := fun f hf => by
    rw [← on_inh h hR v (T := ⟨f, 0, 0, 0⟩) hf one one]
    unfold sumDn; rw [sum_filter_list]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_inh.1 ha
    have h3 := ((inB_iff h hR h1 v).1 h2).2
    by_cases hc : a.f = f
    · rw [if_pos ⟨hc, hc ▸ h3⟩, if_pos hc]
    · rw [if_neg fun h => hc h.1, if_neg hc]
  have sm : sumDn (inh Q lam v) = sumDn (onTile Q lam (emb v ⟨fx v, 0, 0, 0⟩)) + sumDn (onTile Q lam (emb v ⟨fy v, 0, 0, 0⟩)) := by
    rw [key _ tx, key _ ty, ← List.sum_map_add]
    unfold sumDn; congr 1
    refine List.map_congr_left fun a ha => ?_
    have h1 := inh_face h hR v ha
    have h2 := hR.tem (mem_inh.1 ha).1
    have : a.f = fx v ∨ a.f = fy v := by
      revert h1 h2; unfold fx fy tch
      cases a.f <;> intro h1 h2 <;> simp [Face.temporal] at h2 <;> simp [h1]
    rcases this with h3 | h3 <;> rw [h3] <;> simp [ne, ne.symm]
  have ftem : flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩) = if v.2.2 = 0 then -((count (ch Q v).sites lam.wlo : ℝ) - P.ν * (ch Q v).sites.card) else (count (ch Q v).sites lam.whi : ℝ) - P.ν * (ch Q v).sites.card := by
    have o := no_tem hR (T := emb v ⟨ft v, 0, 0, 0⟩) (by rw [emb_f]; exact lt)
    have si := (emb_sites h v (T := ⟨ft v, 0, 0, 0⟩) lt one one).trans (root_sites h v _ lt)
    have ff := emb_f v ⟨ft v, 0, 0, 0⟩
    unfold flux
    rw [ff, o, si]; simp only [NP]; rw [si]
    rcases f2 v.2.2 with hc | hc <;> simp [ft, hc, sumDn]
  rw [ftem, flux_lat _ _ _ (by rw [emb_f]; exact lx), flux_lat _ _ _ (by rw [emb_f]; exact ly)]
  unfold dem; rw [sm]
  rcases f2 v.2.2 with hc | hc
  · rw [if_pos hc, if_pos hc, if_pos hc]; push_cast; ring
  · have : ¬ v.2.2 = 0 := by rw [hc]; decide
    rw [if_neg this, if_neg this, if_neg this]; push_cast; ring
/-- the integers of the step -/
structure Dat (P : Params) (Q : Box) (lam : Record) (J : ℕ) (f : E12 → ℤ) (N : LE → ℕ → ℕ × ℕ → ℤ) (M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ) (u : E12 → ℝ) (Y : ℝ) : Prop where
  bal : ∀ v, out f v = dem Q lam v
  aN : ∀ e, Addv (N e)
  aM : ∀ e, Addv (M e)
  rN : ∀ e, N e 0 (0, 0) = f (lE e)
  rM : ∀ e, M e 0 (0, 0) = f (2, e)
  bN : ∀ e j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N e j k : ℝ) - u (lE e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4
  bM : ∀ e j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(M e j k : ℝ) - P.ν * (mR Q j (e, k)).card - u (2, e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4
  u : ∀ e, |u e| ≤ (1 + 24 * Y) / (Q.s / 2) ^ 2
theorem data (h : Big Q) (hR : Rok Q lam) (hs : 0 < Q.s) (hn : netCount Q lam = 0) {Y : ℝ} (hY : ∀ v : V8, ∀ f, tch v f → |flux P Q lam (emb v ⟨f, 0, 0, 0⟩)| ≤ Y) (J : ℕ) :
    ∃ f N M u, Dat P Q lam J f N M u Y := by
  classical
  have hw : 0 < (Q.s / 2) ^ 2 := by positivity
  let a : E12 → ℝ := fun e => if e.1 = 2 then P.ν * (ch Q (e.2.1, e.2.2, 0)).sites.card else 0
  obtain ⟨f, f1, f2'⟩ := bal8 (dem Q lam) (dem_zero h hR hn) a
  have sc : ∀ v : V8, (ch Q (v.1, v.2.1, 0)).sites = (ch Q v).sites := fun v => by ext x; rw [mem_ch h, mem_ch h]
  have oa : ∀ v, out a v = if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card) := fun v => by
    unfold out; simp only [a]
    rw [if_neg (show ¬ (0 : Fin 3) = 2 by decide), if_neg (show ¬ (1 : Fin 3) = 2 by decide), sc v]; simp
  have res : ∀ v, |(dem Q lam v : ℝ) - out a v| ≤ 3 * Y := fun v => by
    rw [oa, dem_flux h hR v, abs_neg]
    have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
    have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
    have tt : tch v (ft v) := by unfold ft; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp [tch, h]
    have := abs_add_three (flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩)) (flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩)) (flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩))
    linarith [hY v _ tx, hY v _ ty, hY v _ tt]
  have res' : ∀ e, |(f e : ℝ) - a e| ≤ 1 + 24 * Y := fun e => by
    refine (f2' e).trans ?_
    have := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V8)) => res v
    rw [Finset.sum_const, Finset.card_univ] at this
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  let u : E12 → ℝ := fun e => ((f e : ℝ) - a e) / (Q.s / 2) ^ 2
  let rf : ℕ → ℕ × ℕ → ℝ := fun j _ => (Q.s / 2 / 2 ^ j) ^ 2
  have hrf : ∀ j k, rf j k = ∑ c, rf (j + 1) (kid k c) := fun j k => by
    simp only [rf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rw [pow_succ (2 : ℝ) j]; have : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp; try norm_num
    try ring
  have le4 : ∀ {N : ℕ → ℕ × ℕ → ℤ} {x : ℝ} {g : ℕ → ℕ × ℕ → ℝ}, (∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 2) → |(N 0 (0, 0) : ℝ) - g 0 (0, 0)| ≤ 4 →
      ∀ j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 4 := fun h h0 j k h1 h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨a, b⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2; exact h0
    · exact (h j k hj h1 h2).trans (by norm_num)
  have uu : ∀ e, u e * (Q.s / 2) ^ 2 = f e - a e := fun e => div_mul_cancel₀ _ hw.ne'
  have exN : ∀ e : LE, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (lE e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - u (lE e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    have ae : a (lE e) = 0 := by
      simp only [a]; rw [if_neg]; unfold lE dE; simp only; split_ifs <;> decide
    have h0 : |((f (lE e) : ℤ) : ℝ) - 0 * (0 : ℝ) - u (lE e) * rf 0 (0, 0)| ≤ 4 := by
      simp only [rf, pow_zero, div_one]; rw [uu, ae]; simp
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 0 (u (lE e)) (fun _ _ => 0) rf (fun _ _ => by simp) hrf (f (lE e)) h0
    refine ⟨N, n1, n2, le4 (x := 0) (fun j k a b c => by have := n3 j k a b c; simp only [zero_mul, sub_zero] at this; exact this) ?_⟩
    rw [n1]; simpa [rf] using h0
  have exM : ∀ e : Fin 2 × Fin 2, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (2, e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - P.ν * (mR Q j (e, k)).card - u (2, e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    let act : ℕ → ℕ × ℕ → ℝ := fun j k => (mR Q j (e, k)).card
    have hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c) := fun j k => by
      have := siteSum_kids (ch_lat h (e.1, e.2, 0)) (fun _ => 1) .tlo j k
      simpa [siteSum, act, mR] using this
    have h0 : |((f (2, e) : ℤ) : ℝ) - P.ν * act 0 (0, 0) - u (2, e) * rf 0 (0, 0)| ≤ 4 := by
      have : act 0 (0, 0) = (ch Q (e.1, e.2, 0)).sites.card := by simp only [act, mR]; rw [root_sites h _ _ rfl]
      simp only [rf, pow_zero, div_one]; rw [uu, this]; simp [a]
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 P.ν (u (2, e)) act rf hact hrf (f (2, e)) h0
    refine ⟨N, n1, n2, fun j k a b => ?_⟩
    have := le4 (x := 0) (N := N) (g := fun j k => P.ν * act j k + u (2, e) * rf j k) (fun j k a b c => by have := n3 j k a b c; rwa [sub_sub] at this) (by rw [n1, ← sub_sub]; exact h0) j k a b
    rwa [← sub_sub] at this
  choose N n1 n2 n3 using exN
  choose M m1 m2 m3 using exM
  refine ⟨f, N, M, u, f1, n2, m2, n1, m1, n3, m3, fun e => ?_⟩
  simp only [u]; rw [abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (res' e) hw.le
end FH.QG
