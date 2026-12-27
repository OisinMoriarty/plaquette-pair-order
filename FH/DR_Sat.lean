/-
FH.DR_Sat: second reading of Part D: the hypotheses are satisfiable. For EVERY palette with the properties of D.5 and every cube of side
`L ≥ 𝖡`, `256 ∣ L`, at `ν = 1`: a record that is regular with anchors 0, admitted at every price, and in `𝒜(A₅)`; explicit parameters with
`StateOk`; an explicit palette that fits; an explicit `Run` (S-prior with `D_f = D`, for all four assertions), and `FluxConv` to `ℓ = 0`.
NOT SHOWN: that a `Density` exists along some run (needs the thermodynamic limit). No axioms, no `sorry`.
-/
import FH.DR_Refute
import FH.D_ClassA
import FH.Fin_CountQ
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH Letter FH.Fin

/-! ## A word that is the palette word on every elementary tile -/
section word
variable (Pal : Palette) {L : ℕ} (hL : 0 < L)

open Classical in
def stw (J : ℕ) : Word := fun x =>
  if h : ∃ k : ℕ × ℕ, k.1 < 2 ^ J ∧ k.2 < 2 ^ J ∧ x ∈ (⟨.tlo, J, k.1, k.2⟩ : Tile).sites (exBox L hL) then
    Pal.tw ((⟨.tlo, J, h.choose.1, h.choose.2⟩ : Tile).sites (exBox L hL)) ((⟨.tlo, J, h.choose.1, h.choose.2⟩ : Tile).sites (exBox L hL)).card 0 x
  else .c

theorem mem_sites {Q : Box} {T : Tile} {x : Site} : x ∈ T.sites Q ↔ x ∈ Q.sites ∧ ((x.1 : ℝ), (x.2 : ℝ)) ∈ T.region Q := by
  classical
  unfold Tile.sites; simp only [Finset.mem_filter]

theorem sites_face (Q : Box) (T : Tile) (hT : T.f.temporal = true) : T.sites Q = (⟨.tlo, T.j, T.k1, T.k2⟩ : Tile).sites Q := by
  obtain ⟨f, j, a, b⟩ := T
  cases f <;> simp [Face.temporal] at hT <;> rfl

theorem stw_on (h : 256 ∣ L) {T : Tile} (hT : T.f.temporal = true) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) {x : Site}
    (hx : x ∈ T.sites (exBox L hL)) : stw Pal hL T.j x = Pal.tw (T.sites (exBox L hL)) (T.sites (exBox L hL)).card 0 x := by
  rw [sites_face _ T hT] at hx ⊢
  have hex : ∃ k : ℕ × ℕ, k.1 < 2 ^ T.j ∧ k.2 < 2 ^ T.j ∧ x ∈ (⟨.tlo, T.j, k.1, k.2⟩ : Tile).sites (exBox L hL) := ⟨(T.k1, T.k2), h1, h2, hx⟩
  unfold stw
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have hr := mem_sites.1 hx
  obtain ⟨k1, -, k2, -, -, hu⟩ := tile_partition (ex_lattice hL h) .tlo T.j _ (site_root .tlo rfl x hr.1)
  have u1 := hu _ _ hr.2
  have u2 := hu _ _ (mem_sites.1 hc.2.2).2
  have e1 : hex.choose.1 = T.k1 := u2.1.trans u1.1.symm
  have e2 : hex.choose.2 = T.k2 := u2.2.trans u1.2.symm
  rw [e1, e2]

theorem mobile_mono {R R' : Finset Site} (h : R ⊆ R') {w : Word} : Mobile R w → Mobile R' w := by
  rintro (⟨x, hx, h1⟩ | ⟨x, hx, y, hy, h1⟩)
  · exact Or.inl ⟨x, h hx, h1⟩
  · exact Or.inr ⟨x, h hx, y, h hy, h1⟩
theorem mobile_congr' {R : Finset Site} {w w' : Word} (h : ∀ x ∈ R, w x = w' x) : Mobile R w' → Mobile R w := by
  rintro (⟨x, hx, h1⟩ | ⟨x, hx, y, hy, h1, h2, h3⟩)
  · exact Or.inl ⟨x, hx, by rw [h x hx]; exact h1⟩
  · exact Or.inr ⟨x, hx, y, hy, h1, by rw [h x hx]; exact h2, by rw [h x hx, h y hy]; exact h3⟩

/-- count, parity and mobility of `stw` on an elementary temporal tile -/
theorem stw_elem (h : 256 ∣ L) {B : ℕ} (hB : 512 ≤ B) (hBL : B ≤ L) {T : Tile} (hj : T.j ≤ lastLevel B L) (hT : T.f.temporal = true)
    (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    NP (exBox L hL) (stw Pal hL T.j) T = (T.sites (exBox L hL)).card ∧ Mobile (T.sites (exBox L hL)) (stw Pal hL T.j) := by
  have hs := ex_sites hL h T hT h1 h2
  have hBr : (512 : ℝ) ≤ B := by exact_mod_cast hB
  have hr : (B : ℝ) ≤ L / 2 ^ T.j := level_le (by omega) (by exact_mod_cast hBL) hj
  have wd : ∀ k, k < 2 ^ T.j → 16 ≤ xplane 0 false 0 (0 + L) T.j (k + 1) - xplane 0 false 0 (0 + L) T.j k := by
    intro k hk
    have h1 := tile_width 0 false 0 L (by simp) h (L : ℝ) 0 (by simp) T.j k hk
    rw [zero_div, add_zero, abs_lt] at h1
    have : (16 : ℝ) ≤ ((xplane 0 false 0 (0 + L) T.j (k + 1) - xplane 0 false 0 (0 + L) T.j k : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have w1 := wd _ h1
  have w2 := wd _ h2
  set a := xplane 0 false 0 (0 + L) T.j T.k1
  set a' := xplane 0 false 0 (0 + L) T.j (T.k1 + 1)
  set b := xplane 0 false 0 (0 + L) T.j T.k2
  set b' := xplane 0 false 0 (0 + L) T.j (T.k2 + 1)
  have hR : T.sites (exBox L hL) = Finset.Ico a (a + (a' - a).toNat) ×ˢ Finset.Ico b (b + (b' - b).toNat) := by
    rw [hs, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; congr 2 <;> ring
  have key := Pal.tw_ok (a, b) (a' - a).toNat (b' - b).toNat (T.sites (exBox L hL)).card 0 (by omega) (by omega)
  simp only [← hR] at key
  obtain ⟨k1, -, k3⟩ := key (by push_cast; rw [sub_self, abs_zero]; positivity)
  have hc : ∀ x ∈ T.sites (exBox L hL), stw Pal hL T.j x = Pal.tw (T.sites (exBox L hL)) (T.sites (exBox L hL)).card 0 x :=
    fun x hx => stw_on Pal hL h hT h1 h2 hx
  refine ⟨?_, mobile_congr' hc k3⟩
  unfold NP
  rw [← k1]
  exact Finset.sum_congr rfl fun x hx => by rw [hc x hx]

theorem kid_lt {j : ℕ} {k : ℕ × ℕ} (h1 : k.1 < 2 ^ j) (h2 : k.2 < 2 ^ j) (i : Fin 4) : (kid k i).1 < 2 ^ (j + 1) ∧ (kid k i).2 < 2 ^ (j + 1) := by
  have := i.2
  simp only [kid, pow_succ]; constructor <;> omega

/-- the word on the elementary tiles of the box -/
abbrev wJ (B : ℕ) : Word := stw Pal hL (lastLevel B L)

theorem wJ_all (h : 256 ∣ L) {B : ℕ} (hB : 512 ≤ B) (hBL : B ≤ L) : ∀ (d j : ℕ) (f : Face) (k : ℕ × ℕ), f.temporal = true →
    j + d = lastLevel B L → k.1 < 2 ^ j → k.2 < 2 ^ j →
    siteSum (exBox L hL) (fun x => ((wJ Pal hL B x).n : ℝ) - 1) ⟨f, j, k.1, k.2⟩ = 0 ∧
      Mobile ((⟨f, j, k.1, k.2⟩ : Tile).sites (exBox L hL)) (wJ Pal hL B) := by
  intro d
  induction d with
  | zero =>
    intro j f k hf hj h1 h2
    have hj' : j = lastLevel B L := by omega
    subst hj'
    obtain ⟨e1, e2⟩ := stw_elem Pal hL h hB hBL (T := ⟨f, _, k.1, k.2⟩) le_rfl hf h1 h2
    refine ⟨?_, e2⟩
    have : siteSum (exBox L hL) (fun x => ((wJ Pal hL B x).n : ℝ) - 1) ⟨f, lastLevel B L, k.1, k.2⟩ =
      (NP (exBox L hL) (wJ Pal hL B) ⟨f, lastLevel B L, k.1, k.2⟩ : ℝ) - ((⟨f, lastLevel B L, k.1, k.2⟩ : Tile).sites (exBox L hL)).card := by
      simp [siteSum, NP, count]
    rw [this]; exact sub_eq_zero.2 (by exact_mod_cast e1)
  | succ d ih =>
    intro j f k hf hj h1 h2
    have hk := fun i => ih (j + 1) f (kid k i) hf (by omega) (kid_lt h1 h2 i).1 (kid_lt h1 h2 i).2
    constructor
    · rw [siteSum_kids (ex_lattice hL h)]
      exact Finset.sum_eq_zero fun i _ => (hk i).1
    · refine mobile_mono (fun x hx => ?_) (hk 0).2
      obtain ⟨m1, m2⟩ := mem_sites.1 hx
      refine mem_sites.2 ⟨m1, ?_⟩
      rw [(kids_partition (ex_lattice hL h) f j k).1]
      exact Set.mem_iUnion.2 ⟨0, m2⟩
end word

/-! ## The record -/
section record
variable (Pal : Palette) {L : ℕ} (hL : 0 < L) {P : Params}

/-- end words `stw`, no actions -/
def rec0 (B : ℕ) : Record := ⟨wJ Pal hL B, wJ Pal hL B, []⟩

variable (h : 256 ∣ L) (hB : 512 ≤ P.B) (hBL : P.B ≤ L) (hν : P.ν = 1)
include h hB hBL hν

theorem rec0_flux {T : Tile} (hT : T.j ≤ lastLevel P.B L ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j) : flux P (exBox L hL) (rec0 Pal hL P.B) T = 0 := by
  rw [flux_eq, hν]
  have e : onSum (exBox L hL) (rec0 Pal hL P.B) (fun a => a.u.dn) T = 0 := rfl
  rw [e]
  by_cases hf : T.f.temporal = true
  · have := (wJ_all Pal hL h hB hBL (lastLevel P.B L - T.j) T.j T.f (T.k1, T.k2) hf (by omega) hT.2.1 hT.2.2).1
    simp only [rec0, this]; simp
  · have e1 : T.f ≠ .thi := by rintro h; rw [h] at hf; exact hf rfl
    have e2 : T.f ≠ .tlo := by rintro h; rw [h] at hf; exact hf rfl
    simp [e1, e2]

theorem rec0_good {T : Tile} (hT : T.j ≤ lastLevel P.B L ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j) {x : ℝ} (hx : 0 ≤ x) :
    ¬ Bad P x (exBox L hL) (rec0 Pal hL P.B) T := by
  have hw : 0 ≤ x * T.width (exBox L hL) ^ 2 := by positivity
  unfold Bad
  split
  · next hf =>
    have hword : (if T.f = .tlo then (rec0 Pal hL P.B).wlo else (rec0 Pal hL P.B).whi) = wJ Pal hL P.B := by split <;> rfl
    have h3 := wJ_all Pal hL h hB hBL (lastLevel P.B L - T.j) T.j T.f (T.k1, T.k2) hf (by omega) hT.2.1 hT.2.2
    simp only [hword]
    rintro (h' | h' | h')
    · have h4 : (NP (exBox L hL) (wJ Pal hL P.B) T : ℝ) - P.ν * (T.sites (exBox L hL)).card = 0 := by
        rw [← h3.1, hν]; simp [siteSum, NP, count]
      rw [h4, abs_zero] at h'; exact absurd h' (not_lt.2 hw)
    · rw [rec0_flux Pal hL h hB hBL hν hT, abs_zero] at h'; exact absurd h' (not_lt.2 hw)
    · exact h' h3.2
  · have e : onTile (exBox L hL) (rec0 Pal hL P.B) T = [] := rfl
    rw [e]
    rintro ⟨θ, h | h⟩ <;> simp [sumDn] at h <;> exact absurd h (not_lt.2 hw)

omit h hB hBL hν in
theorem tile_ok {T : Tile} (hT : T ∈ allTiles P.B (exBox L hL)) : T.j ≤ lastLevel P.B L ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
  obtain ⟨h1, h2⟩ := mem_allTiles hT
  exact ⟨h1, (mem_tilesAt_D.1 h2).2⟩

omit h hB hBL hν in
theorem rec0_net : netCount (exBox L hL) (rec0 Pal hL P.B) = 0 ∧ netParity (exBox L hL) (rec0 Pal hL P.B) = 0 := by
  simp [netCount, netParity, rec0, sumDn]

/-- **Regular data exist**, for every palette (Definition D.5), with anchors 0. -/
theorem rec0_regular : Regular Pal P (exBox L hL) (rec0 Pal hL P.B) 0 where
  wf := by simp [WellFormed, rec0]
  half := by simp [rec0]
  site := by simp [rec0]
  net := (rec0_net Pal hL).1
  par := (rec0_net Pal hL).2
  face := fun f => by
    refine ⟨fun _ T _ _ => ⟨⟨0, false, false, by simp [onTile, rec0, portLetters]⟩, by simp [onTile, rec0]⟩, fun hf T hT hTf => ⟨0, fun x hx => ?_⟩, ?_⟩
    · have hword : (if f = .tlo then (rec0 Pal hL P.B).wlo else (rec0 Pal hL P.B).whi) = wJ Pal hL P.B := by split <;> rfl
      obtain ⟨t1, t2, t3⟩ := mem_tilesAt_D.1 hT
      have hj : T.j = lastLevel P.B L := t1
      have hf' : T.f.temporal = true := by rw [hTf]; exact hf
      have e := (stw_elem Pal hL h hB hBL (T := T) hj.le hf' (by rw [t1]; exact t2) (by rw [t1]; exact t3)).1
      rw [hword]
      unfold wJ
      rw [← hj, e]
      exact stw_on Pal hL h hf' (by rw [t1]; exact t2) (by rw [t1]; exact t3) hx
    · intro T hT _
      rw [rec0_flux Pal hL h hB hBL hν (tile_ok hL hT)]; simp

/-- the record passes tests 1-7 with every nonnegative tolerance and at every price -/
theorem rec0_passes (t : Tol) (hm : 0 ≤ t.mult) (hh : 0 ≤ t.h) (hC : 0 ≤ t.C) (hA : 0 ≤ t.A5) (H : ℝ≥0∞) :
    Passes P t H (exBox L hL) (rec0 Pal hL P.B) := by
  have hLs : (0 : ℝ) ≤ (exBox L hL).s := by simp [exBox]
  have hTT : 0 ≤ TT P H (exBox L hL).s := by unfold TT; positivity
  have hclock : (rec0 Pal hL P.B).clock = [] := rfl
  have hKP : ∀ T, KP (exBox L hL) (rec0 Pal hL P.B) T = 0 := fun T => rfl
  refine ⟨⟨⟨fun j => ?_, by simp [rec0]⟩, by simp [Record.caps, rec0], (rec0_net Pal hL).2, fun _ => (rec0_net Pal hL).1⟩, ?_, ?_, ?_, fun _ => ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · have half : ∀ m : ℤ, η < |1 / 2 + (m : ℝ)| := by
      intro m
      unfold η
      rcases le_or_gt 0 m with hm | hm
      · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [abs_of_nonpos (by linarith)]; linarith
    constructor
    · have := half (-j); push_cast at this; simp only [exBox]; convert this using 2
    · have := half (L - j); push_cast at this; simp only [Box.t1, exBox]; convert this using 2; ring
  · unfold test2; simp only [hKP]; simp; positivity
  · exact ⟨by rw [hclock]; exact ⟨List.nodup_nil, capOrd_of_nocap (by simp [rec0])⟩, by rw [hclock]; simp⟩
  · unfold test4
    rw [hclock]
    have : gaps [] = [] := by simp [gaps]
    rw [this]
    simp only [List.map_nil, List.sum_nil]
    split <;> positivity
  · unfold test5
    rw [Finset.sum_eq_zero fun T hT => by rw [rec0_flux Pal hL h hB hBL hν (tile_ok hL hT)]; simp [hfun], zero_div]
    exact hA
  · exact fun T hT hb => absurd hb (rec0_good Pal hL h hB hBL hν (tile_ok hL hT) hh)
  · classical
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) (by positivity)
    exact absurd (Finset.mem_filter.1 hT).2 (rec0_good Pal hL h hB hBL hν (tile_ok hL (Finset.mem_filter.1 hT).1) hh)
  · unfold test7
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) (by positivity)
    rw [hKP]
    have : 0 ≤ t.C * (exBox L hL).s ^ (2 * P.σ) * T.width (exBox L hL) ^ 2 := by positivity
    rw [max_eq_left (by push_cast; linarith), mul_zero]

theorem rec0_admitted (hh : 0 ≤ P.h₀) (hC : 0 ≤ P.C₀) (H : ℝ≥0∞) : Admitted P H (exBox L hL) (rec0 Pal hL P.B) :=
  ⟨by simp [WellFormed, rec0], rfl, rec0_passes Pal hL h hB hBL hν _ zero_le_one hh hC zero_le_one H⟩

/-- **The class `𝒜(A₅)` of Theorem D.17 is not empty.** -/
theorem rec0_classA (hh : 0 ≤ P.h₀) (hC : 0 ≤ P.C₀) {A₅ : ℝ} (hA : 0 ≤ A₅) (Csep : ℝ) : ClassA P A₅ Csep (exBox L hL) (rec0 Pal hL P.B) where
  wf := by simp [WellFormed, rec0]
  tests := rec0_passes Pal hL h hB hBL hν _ (by simp [tolD17]) (by simp [tolD17, hh]) (by simp [tolD17, hC]) hA ⊤
  added := by
    have e : (rec0 Pal hL P.B).added = [] := rfl
    refine ⟨by simp [e], by simp [e], by simp [e], by simp [e], by simp [e], by simp [e], fun T _ => ?_⟩
    have : nAdded (exBox L hL) (rec0 Pal hL P.B) T = 0 := rfl
    rw [this]; unfold κad; push_cast; positivity
end record
#print axioms rec0_regular
#print axioms rec0_admitted
#print axioms rec0_classA
end FH.DR
