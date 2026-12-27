/-
FH.V_D8s: (sceptical check of `Assumed`) `D_8'_19` (field `d8'` of `Asm14R`) is FALSE as encoded, given Lemma D.7(2). `SlotsOk` separates the times on
standard faces of `W` from the raw clock only near parents of bad tiles; at a site on the edge between a raw face and a standard face a raw action `c → d` and a
standard action `c → e` may then have the SAME time, and the kernel of `W` is zero. No axioms, no `sorry`.
-/
import FH.U_D1
import FH.DR_Sat2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V
open FH FH.DR Letter FH.Fin

theorem split_time (t : ℝ) : ∀ l : List Timed, (l.Pairwise fun a b => a.t ≤ b.t) →
    l = (l.filter fun a => decide (a.t < t)) ++ ((l.filter fun a => decide (a.t = t)) ++ l.filter fun a => decide (t < a.t))
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := split_time t l h2
    rcases lt_trichotomy a.t t with c | c | c
    · simp only [List.filter_cons, c, c.ne, not_lt.2 c.le, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, List.cons_append]
      rw [← ih]
    · have e : (l.filter fun b => decide (b.t < t)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa [← c] using h1 b hb
      rw [e] at ih
      simp only [List.filter_cons, c, lt_irrefl, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, e, List.nil_append, List.cons_append]
      rw [List.nil_append] at ih; rw [← ih]
    · have e : (l.filter fun b => decide (b.t < t)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa using (c.trans_le (h1 b hb)).le
      have e' : (l.filter fun b => decide (b.t = t)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa using (c.trans_le (h1 b hb)).ne'
      rw [e, e'] at ih
      simp only [List.filter_cons, c, c.ne', not_lt.2 c.le, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, e, e', List.nil_append]
      simp only [List.nil_append] at ih; rw [← ih]

/-- two prescribed actions at one site and one time that both need the letter `c` and both remove it: no history -/
theorem clash_run {t : ℝ} {x : Site} {r : List Timed} (hr : ∀ a ∈ r, a.t ≠ t) (w : Word) :
    run (chron (⟨t, [⟨x, .c, .d⟩], false⟩ :: ⟨t, [⟨x, .c, .e⟩], false⟩ :: r)) w = none := by
  set A : Timed := ⟨t, [⟨x, .c, .d⟩], false⟩
  set B : Timed := ⟨t, [⟨x, .c, .e⟩], false⟩
  set l := chron (A :: B :: r) with hl
  have hp : (l.filter fun a => decide (a.t = t)).Perm [A, B] := by
    refine ((chron_perm _).filter _).trans (List.Perm.of_eq ?_)
    have e : (r.filter fun a => decide (a.t = t)) = [] := List.filter_eq_nil_iff.2 fun b hb => by simpa using hr b hb
    simp [A, B, e]
  have two : ∀ w : Word, run [A, B] w = none ∧ run [B, A] w = none := by
    intro w
    by_cases h : w x = .c <;> simp [run, runUnits, Unit1.app, A, B, h]
  have h2 : (l.filter fun a => decide (a.t = t)) = [A, B] ∨ (l.filter fun a => decide (a.t = t)) = [B, A] := by
    generalize (l.filter fun a => decide (a.t = t)) = m at hp
    have hlen := hp.length_eq
    match m, hlen with
    | [p, q], _ =>
      have hAB : A ≠ B := by simp [A, B]
      have h1 : p ∈ [A, B] := hp.mem_iff.1 (by simp)
      have h2 : q ∈ [A, B] := hp.mem_iff.1 (by simp)
      have hnd : ([p, q] : List Timed).Nodup := hp.nodup_iff.2 (by simp [hAB])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hnd.1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hnd.1
  rw [split_time t l (chron_sorted _), run_append]
  cases h : run (l.filter fun a => decide (a.t < t)) w with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    rw [run_append]
    rcases h2 with e | e <;> rw [e]
    · rw [(two v).1]; rfl
    · rw [(two v).2]; rfl

/-- the kernel is zero -/
theorem clash_kernel (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word) (t : ℝ) (x : Site) :
    kernel P g b Φ Q w w' [⟨t, [⟨x, .c, .d⟩], false⟩, ⟨t, [⟨x, .c, .e⟩], false⟩] = 0 := by
  unfold kernel
  refine ENNReal.tsum_eq_zero.2 fun n => ENNReal.tsum_eq_zero.2 fun ev => ?_
  have hz : ∀ᵐ ts : Fin n → ℝ ∂volume, ∀ i, ts i ≠ t := by
    rw [ae_all_iff]; intro i
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i t
  rw [lintegral_eq_zero_iff' ?_]
  · refine ae_restrict_of_ae ?_
    filter_upwards [hz] with ts h
    unfold weight allActs
    refine if_neg ?_
    rintro ⟨-, v, hv, -⟩
    rw [List.cons_append, List.cons_append, List.nil_append, clash_run (fun a ha => ?_)] at hv
    · exact absurd hv (by simp)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact h i
  · refine AEMeasurable.congr (aemeasurable_const (b := (0 : ℝ≥0∞))) (ae_restrict_of_ae ?_)
    filter_upwards [hz] with ts h
    unfold weight allActs
    symm
    refine if_neg ?_
    rintro ⟨-, v, hv, -⟩
    rw [List.cons_append, List.cons_append, List.nil_append, clash_run (fun a ha => ?_)] at hv
    · exact absurd hv (by simp)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact h i

/-! ## The data -/
section data
variable (Pal : Palette) {L : ℕ} (hL : 0 < L)

theorem xplane_two (a : ℕ) : ∀ j k : ℕ, j + 8 ≤ a → k ≤ 2 ^ j → xplane 0 false 0 (0 + ((2 ^ a : ℕ) : ℤ)) j k = k * 2 ^ (a - j)
  | 0, k, _, hk => by
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl <;> simp [xplane]
  | j + 1, k, hj, hk => by
    have hp : (2 : ℤ) ^ (a - j) = 2 * 2 ^ (a - (j + 1)) := by rw [← pow_succ']; congr 1; omega
    have hk' : k ≤ 2 * 2 ^ j := by rw [pow_succ] at hk; omega
    unfold xplane
    split
    · next h =>
      rw [xplane_two a j (k / 2) (by omega) (by omega), hp]
      have : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) := by omega
      rw [this]; push_cast; ring_nf; 
      try omega
    · next h =>
      rw [xplane_two a j (k / 2) (by omega) (by omega), xplane_two a j (k / 2 + 1) (by omega) (by omega), hp]
      have h2 : (k : ℤ) = 2 * ((k / 2 : ℕ) : ℤ) + 1 := by omega
      have e8 : (2 : ℤ) ^ (a - (j + 1)) = 256 * 2 ^ (a - (j + 1) - 8) := by
        rw [show (256 : ℤ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; omega
      set m : ℤ := ((k / 2 : ℕ) : ℤ)
      have e : ((((m * (2 * 2 ^ (a - (j + 1))) + ((k / 2 + 1 : ℕ) : ℤ) * (2 * 2 ^ (a - (j + 1))) : ℤ) : ℚ) / 2 - ((0 : ℤ) : ℚ)) / (b₀ : ℚ)) =
          (((2 * m + 1) * 2 ^ (a - (j + 1) - 8) : ℤ) : ℚ) := by
        rw [e8]; push_cast; simp only [b₀, m]; push_cast; ring
      unfold roundTo
      rw [if_neg (by simp), e, Int.floor_intCast, h2, e8]
      simp only [b₀]; push_cast; ring

/-- area of a temporal tile of a dyadic cube -/
theorem card_two {a : ℕ} {T : Tile} (hT : T.f.temporal = true) (hj : T.j + 8 ≤ a) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) (h0 : 0 < 2 ^ a) :
    ((T.sites (exBox (2 ^ a) h0)).card : ℝ) = T.width (exBox (2 ^ a) h0) ^ 2 := by
  have h256 : 256 ∣ 2 ^ a := by rw [show 256 = 2 ^ 8 by norm_num]; exact pow_dvd_pow 2 (by omega)
  rw [ex_sites h0 h256 T hT h1 h2, xplane_two a _ _ hj h1.le, xplane_two a _ _ hj h1, xplane_two a _ _ hj h2.le, xplane_two a _ _ hj h2]
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  have e : ∀ k : ℕ, (((k + 1 : ℕ) : ℤ) * 2 ^ (a - T.j) - k * 2 ^ (a - T.j)).toNat = 2 ^ (a - T.j) := by
    intro k
    have : (((k + 1 : ℕ) : ℤ) * 2 ^ (a - T.j) - k * 2 ^ (a - T.j)) = ((2 ^ (a - T.j) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [e, e]
  have : T.width (exBox (2 ^ a) h0) = 2 ^ (a - T.j) := by
    unfold Tile.width exBox
    rw [div_eq_iff (by positivity), ← pow_add]; push_cast; congr 1; omega
  rw [this]; push_cast; ring

def rawA (t : ℝ) : Action := ⟨t, ⟨(0, 0), .c, .d⟩, .x1lo, (((0 : ℤ) : ℝ), t), .half⟩
def stdA (t : ℝ) : Action := ⟨t, ⟨(0, 0), .c, .e⟩, .x2lo, (((0 : ℤ) : ℝ), t), .half⟩
/-- the record of the root: one raw half-action -/
def rcQ (w : Word) (t : ℝ) : Record := ⟨w, w, [rawA t]⟩
/-- the record of the box: the same, and one action on the standard face `x₂ = 0` at the same site and time -/
def rcW (w : Word) (t : ℝ) : Record := ⟨w, w, [rawA t, stdA t]⟩

theorem zfree_zero (S : State) (ext : Ext) (Q : Box) (w : Word) (t : ℝ) : Zfree S 0 ext Q (rcW w t) = 0 := by
  unfold Zfree Zcirc
  exact clash_kernel _ _ _ _ _ _ _ _ _
end data

open Classical in
theorem onTile_W (Q : Box) (w : Word) (t : ℝ) (T : Tile) : onTile Q (rcW w t) T =
    (if T.f = .x1lo ∧ (((0 : ℤ) : ℝ), t) ∈ T.region Q then [rawA t] else []) ++ (if T.f = .x2lo ∧ (((0 : ℤ) : ℝ), t) ∈ T.region Q then [stdA t] else []) := by
  classical
  unfold onTile rcW
  simp only [List.filter_cons, List.filter_nil, rawA, stdA, eq_comm (b := T.f), decide_eq_true_eq]
  split_ifs <;> simp_all
open Classical in
theorem onTile_Q (Q : Box) (w : Word) (t : ℝ) (T : Tile) : onTile Q (rcQ w t) T =
    (if T.f = .x1lo ∧ (((0 : ℤ) : ℝ), t) ∈ T.region Q then [rawA t] else []) := by
  classical
  unfold onTile rcQ
  simp only [List.filter_cons, List.filter_nil, rawA, eq_comm (b := T.f), decide_eq_true_eq]

theorem abs_dn_le (Q : Box) (w : Word) (t : ℝ) (T : Tile) (p : Action → Bool) : |((sumDn ((onTile Q (rcW w t) T).filter p) : ℤ) : ℝ)| ≤ 1 := by
  rw [onTile_W]
  by_cases h1 : T.f = .x1lo
  · have h2 : T.f ≠ .x2lo := by rw [h1]; decide
    simp only [h1, h2, false_and, if_false, List.append_nil, true_and, reduceCtorEq]
    split_ifs <;> (try simp only [List.filter_cons, List.filter_nil]) <;> (try split_ifs) <;> simp [sumDn, rawA, Unit1.dn, Letter.n]
  · simp only [h1, false_and, if_false, List.nil_append]
    split_ifs <;> (try simp only [List.filter_cons, List.filter_nil]) <;> (try split_ifs) <;> simp [sumDn, stdA, Unit1.dn, Letter.n]

section main
variable {P₀ : Params} {c : DConst} {Pal : Palette}

/-- distance of a time in the first slot from the elementary planes -/
theorem plane_dist {Q : Box} {J : ℕ} {u B : ℝ} (hQ : Q.len / 2 ^ J = B) (h0 : 0 < u) (h1 : u ≤ B / 2) (k : ℕ) :
    u ≤ |Q.t0 + u - tplane Q J k| := by
  have e : tplane Q J k = Q.t0 + k * B := by unfold tplane; rw [← hQ]; ring
  rw [e]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [abs_of_pos h0]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : B ≤ k * B := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith

set_option maxHeartbeats 2000000 in
/-- **`D_8'_19` contradicts Lemma D.7(2)** (field `d7`), as soon as the standing conditions hold for some state with density near one. -/
theorem not_D_8'_19 (hfit : Pal.Fits P₀.B) (hN : 0 < Pal.N) {k : ℝ} (hk : KOk P₀ c k)
    (hS : ∀ δ > 0, ∃ S, SOk P₀ (c.kk k) S ∧ |S.P.ν - 1| ≤ δ) (h7 : D7c P₀ c Pal) : ¬ D_8'_19 P₀ c Pal := by
  classical
  rintro ⟨cH, hcH, C₁, Cρ, -, -, h8⟩
  obtain ⟨CB, C, L₀, h8⟩ := h8 k hk (2 * P₀.B) 1 le_rfl
  obtain ⟨CB7, h7⟩ := h7 k hk
  obtain ⟨S₀, hS₀, -⟩ := hS 1 one_pos
  have hs0 : 0 < c.hstar := hS₀.d1.hspos
  have hCra : 1 ≤ c.Cra := hS₀.d1.Cra1
  obtain ⟨S, hS, hν⟩ := hS (min cH (c.hstar / (2 * c.Cra))) (lt_min hcH (by positivity))
  have hd := hS.d1
  have hσ := hS.exp.σpos
  obtain ⟨h256, h512⟩ := grain512 hS.toStateOk
  have eB : S.P.B = P₀.B := hS.same.B
  obtain ⟨i, hi⟩ := hd.Bdy
  -- the time
  set u := Pal.lo 0 with hu
  have hu0 : 0 < u := Pal.hgap.trans_le Pal.first
  have hmono : ∀ n, u ≤ Pal.lo n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih => have := Pal.step n; have := Pal.hlen; have := Pal.hgap; linarith
  have huB : u ≤ (S.P.B : ℝ) / 2 := by rw [eB]; exact (hmono _).trans hfit
  -- the side
  have hBr : (512 : ℝ) ≤ S.P.B := by exact_mod_cast h512
  have hlim : Tendsto (fun n : ℕ => (S.P.B : ℝ) * 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by linarith)
  have hq : Tendsto (fun x : ℝ => Real.exp (-(x ^ (4 * S.P.σ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by linarith))
  have hq2 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop one_pos
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((hlim.eventually_ge_atTop L₀).and ((hlim.eventually_ge_atTop (2 * S.P.B)).and
    ((hlim.eventually (hq.eventually (ge_mem_nhds hu0))).and (hlim.eventually (hq2.eventually (ge_mem_nhds hu0)))))).exists
  have hBL2 : S.P.B * 2 ^ n = 2 ^ (8 + i + n) := by rw [hi]; simp only [b₀]; rw [pow_add, pow_add]; norm_num
  set a := 8 + i + n with ha
  have h0 : 0 < 2 ^ a := by positivity
  set W := exBox (2 ^ a) h0 with hW
  have hWs : W.s = (S.P.B : ℝ) * 2 ^ n := by
    show ((2 ^ a : ℕ) : ℝ) = _; rw [← hBL2]; push_cast; ring
  have hWlen : W.len = W.s := rfl
  have hB0 : 0 < S.P.B := by omega
  have hBW : (S.P.B : ℝ) ≤ W.s := by rw [hWs]; linarith
  have hlast : lastLevel S.P.B W.s = n := by
    unfold lastLevel
    rw [hWs, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by linarith : (S.P.B : ℝ) ≠ 0)]
    have : ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.floor_natCast, Nat.log_pow (by norm_num)]
  have hWdiv : W.len / 2 ^ lastLevel S.P.B W.s = S.P.B := by
    rw [hlast, hWlen, hWs]; field_simp
  have h256L : 256 ∣ 2 ^ a := by rw [← hBL2]; exact h256.mul_right _
  have hBLn : S.P.B ≤ 2 ^ a := by rw [← hBL2]; exact Nat.le_mul_of_pos_right _ (by positivity)
  set w : Word := wJ Pal h0 S.P.B with hw
  set t := W.t0 + u with ht
  have htlo : W.t0 < t := by rw [ht]; linarith
  have hthi : t < W.t0 + S.P.B := by rw [ht]; linarith
  have hthi' : t < W.t1 := by unfold Box.t1; rw [hWlen]; linarith
  have h00 : ((0, 0) : Site) ∈ W.sites := by
    simp only [Box.sites, hW, exBox, Finset.mem_product, Finset.mem_Ico]; refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> · rw [zero_add]; exact_mod_cast h0
  have htil : ∀ {T : Tile}, T ∈ allTiles S.P.B W → T.j ≤ n ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_allTiles hT
    exact ⟨hlast ▸ h1, (mem_tilesAt_D.1 h2).2⟩
  -- the regular data of the pure model with the same word
  have hreg := rec0_regular Pal h0 (P := { S.P with ν := 1 }) h256L h512 hBLn rfl
  have hwid : ∀ T ∈ allTiles S.P.B W, (S.P.B : ℝ) ≤ T.width W := fun T hT => width_ge hB0 hBW hT
  have hhB : 1 ≤ S.P.h₀ * (S.P.B : ℝ) ^ 2 := by
    have h1 := hd.cB
    have h2 := hd.Cgen6
    have h3 : (0 : ℝ) < (S.P.B : ℝ) ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ h3] at h1
    linarith
  have hgood : ∀ T ∈ allTiles S.P.B W, T.f ∈ ({.x1lo} : Finset Face) → ¬ Bad S.P S.P.h₀ W (rcW w t) T := by
    intro T hT hf
    have hf : T.f = .x1lo := by simpa using hf
    have h1 : 1 ≤ S.P.h₀ * T.width W ^ 2 := hhB.trans (by have := hwid T hT; have := hd.h0pos; gcongr)
    unfold Bad
    rw [if_neg (by rw [hf]; decide)]
    rintro ⟨θ, h | h⟩
    · exact absurd (h.trans_le (abs_dn_le _ _ _ _ _)) (not_lt.2 h1)
    · exact absurd (h.trans_le (abs_dn_le _ _ _ _ _)) (not_lt.2 h1)
  have hzero : allTiles S.P.B W ⊇ tilesAt 0 := by
    intro T hT
    unfold allTiles
    exact Finset.mem_biUnion.2 ⟨0, by simp, hT⟩
  have hnp : ∀ T ∈ allTiles S.P.B W, T.f.temporal = true → (NP W w T : ℝ) = (T.sites W).card := by
    intro T hT hf
    obtain ⟨j1, j2, j3⟩ := htil hT
    have h3 := (wJ_all Pal h0 h256L h512 hBLn (lastLevel S.P.B ((2 ^ a : ℕ) : ℝ) - T.j) T.j T.f (T.k1, T.k2) hf
      (by have : lastLevel S.P.B ((2 ^ a : ℕ) : ℝ) = n := hlast
          omega) j2 j3).1
    have : siteSum W (fun x => ((w x).n : ℝ) - 1) T = NP W w T - (T.sites W).card := by simp [siteSum, NP, count]
    rw [this] at h3; linarith
  have hcard : ∀ T ∈ allTiles S.P.B W, T.f.temporal = true → ((T.sites W).card : ℝ) = T.width W ^ 2 := by
    intro T hT hf
    obtain ⟨j1, j2, j3⟩ := htil hT
    exact card_two hf (by omega) j2 j3 h0
  -- anchors
  let v : Face → ℝ := fun f => match f with | .thi => 1 - S.P.ν | .tlo => -(1 - S.P.ν) | _ => 0
  have hv : ∀ f, |v f| ≤ |S.P.ν - 1| := by
    intro f
    cases f <;> simp only [v, abs_zero, abs_nonneg, abs_neg] <;> rw [abs_sub_comm]
  have hRB : RawBox Pal S.P S.P.h₀ W (rcW w t) {.x1lo} v := by
    refine ⟨?_, ?_, ?_, ?_, by decide, fun T hT hf => hgood T (hzero hT) hf⟩
    · intro b hb
      simp only [rcW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨h00, htlo, hthi', fun _ => ⟨rfl, by simp [rawA, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
      · exact ⟨h00, htlo, hthi', fun _ => ⟨rfl, by simp [stdA, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · intro f hf
      have hf : f ≠ .x1lo := by simpa using hf
      refine ⟨fun hft T hT hTf => ?_, fun hft T hT hTf => ?_, fun T hT hTf => ?_⟩
      · obtain ⟨j1, j2, j3⟩ := mem_tilesAt_D.1 hT
        have h1 : T.f ≠ .x1lo := by rw [hTf]; exact hf
        unfold StdLateral
        rw [onTile_W]
        simp only [h1, false_and, if_false, List.nil_append]
        split_ifs with h2
        · refine ⟨⟨1, false, false, by simp [portLetters, stdA]⟩, fun b hb => ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          have h3 := h2.2
          have hT0 : T.k2 = 0 := by
            obtain ⟨f', j', k1, k2⟩ := T
            simp only at h2 j1; obtain ⟨rfl, -⟩ := h2
            have h4 := h3.2.1
            by_contra hne
            have h5 : (1 : ℝ) ≤ k2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
            simp only at h4
            have e : tplane W j' k2 = W.t0 + k2 * S.P.B := by unfold tplane; rw [← hWdiv, j1]; ring
            rw [e] at h4
            have : (S.P.B : ℝ) ≤ k2 * S.P.B := by nlinarith
            linarith
          have e : tplane W T.j T.k2 = W.t0 := by unfold tplane; rw [hT0]; simp
          refine ⟨0, hN, ?_, ?_⟩ <;> rw [e] <;> show _ ≤ _
          · exact le_of_eq rfl
          · have := Pal.hlen
            show W.t0 + u ≤ W.t0 + u + Pal.len
            linarith
        · exact ⟨⟨0, false, false, by simp [portLetters]⟩, fun b hb => absurd hb (by simp)⟩
      · have := (hreg.face f).tem hft T hT hTf
        have e : (if f = .tlo then (rcW w t).wlo else (rcW w t).whi) = w := by split <;> rfl
        have e' : (if f = .tlo then (rec0 Pal h0 S.P.B).wlo else (rec0 Pal h0 S.P.B).whi) = w := by split <;> rfl
        rw [e]; rw [show ({ S.P with ν := 1 } : Params).B = S.P.B from rfl, e'] at this
        exact this
      · by_cases hft : f.temporal = true
        · have hft' : T.f.temporal = true := by rw [hTf]; exact hft
          have h1 := hnp T hT hft'
          have h2 := hcard T hT hft'
          have h3 : onTile W (rcW w t) T = [] := by
            rw [onTile_W, if_neg, if_neg]; rfl
            · rintro ⟨h, -⟩; rw [h] at hft'; exact absurd hft' (by decide)
            · rintro ⟨h, -⟩; rw [h] at hft'; exact absurd hft' (by decide)
          unfold flux
          rw [h3]
          have h1' : (NP W (rcW w t).whi T : ℝ) = T.width W ^ 2 := h1.trans h2
          have h1'' : (NP W (rcW w t).wlo T : ℝ) = T.width W ^ 2 := h1.trans h2
          rw [h1', h1'', h2]
          subst hTf
          cases hh : T.f <;> rw [hh] at hft <;> simp only [Face.temporal, Bool.false_eq_true] at hft <;> simp only [v, sumDn, List.map_nil, List.sum_nil, Int.cast_zero]
          · rw [show -(T.width W ^ 2 - S.P.ν * T.width W ^ 2) - 0 - -(1 - S.P.ν) * T.width W ^ 2 = 0 by ring]; norm_num
          · rw [show (T.width W ^ 2 - S.P.ν * T.width W ^ 2) - 0 - (1 - S.P.ν) * T.width W ^ 2 = 0 by ring]; norm_num
        · have h1 := abs_dn_le W w t T (fun _ => true)
          rw [List.filter_true] at h1
          subst hTf
          unfold flux
          cases hh : T.f <;> rw [hh] at hft <;> simp only [Face.temporal, not_true_eq_false, not_false_eq_true, Bool.false_eq_true] at hft <;>
            simp only [v, zero_mul, sub_zero, abs_neg] <;> linarith
    · simp [netCount, rcW, sumDn, rawA, stdA, Unit1.dn, Letter.n]
    · simp [netParity, rcW, rawA, stdA, Unit1.dpar, Letter.par]
  have hnear : Near (c.kk k) W := by
    have hK : 0 ≤ Kn (c.kk k) W.s := by
      unfold Kn
      have h1 := hd.k0
      have h2 := hd.cPb
      have h3 : (0 : ℝ) < b₀ := by norm_num [b₀]
      have h4 : 0 < (c.kk k).cP := h3.trans_le h2
      refine le_min (by nlinarith) ?_
      have : 0 ≤ W.s := by linarith
      positivity
    refine ⟨ex_lattice h0 h256L, ?_, ?_, ?_⟩ <;> · simp only [hW, exBox, sub_self, abs_zero]; exact hK
  have hclock : (rcQ w t).clock = [t] := by simp [Record.clock, rcQ, rawA]
  have hdist : ∀ j : ℕ, u ≤ |t - tplane W (lastLevel S.P.B W.s) j| := fun j => plane_dist hWdiv hu0 huB j
  have hQs1 : W.s ^ (-(1 : ℝ)) ≤ u := by rw [hWs]; exact hn4
  have hT0 : ∀ T ∈ allTiles S.P.B W, T.f ∈ ({.x1lo} : Finset Face) → onTile W (rcQ w t) T = onTile W (rcW w t) T := by
    intro T _ hf
    have hf : T.f = .x1lo := by simpa using hf
    rw [onTile_Q, onTile_W, if_neg (c := T.f = .x2lo ∧ _) (by rw [hf]; simp), List.append_nil]
  have hroot : RootTests S.P 1 (1 * S.P.C₀) S.P.ζ (∑ T ∈ (allTiles S.P.B W).filter (fun T => T.width W ≤ 3 * W.s ^ S.P.ζ),
    T.width W * max 0 (KP W (rcQ w t) T - (1 * S.P.C₀) * W.s ^ (2 * S.P.σ) * T.width W ^ 2)) 1 W (rcQ w t) := by
    refine ⟨?_, ⟨⟨by rw [hclock]; simp, capOrd_of_nocap (by simp [rcQ, rawA])⟩, fun r hr j _ => ?_⟩, ?_, le_rfl⟩
    · unfold test2
      have h1 : ∀ T ∈ tilesAt (lastLevel S.P.B W.s), KP W (rcQ w t) T ≤ 1 := fun T _ => by
        unfold KP; rw [onTile_Q]; split_ifs <;> simp
      have h2 : ((∑ T ∈ tilesAt (lastLevel S.P.B W.s), KP W (rcQ w t) T : ℕ) : ℝ) ≤ (tilesAt (lastLevel S.P.B W.s)).card := by
        exact_mod_cast (Finset.sum_le_card_nsmul _ _ 1 h1).trans (by simp)
      have h3 := h2.trans (card_tilesAt _)
      rw [hlast] at h3 ⊢
      have hW1 : 1 ≤ W.s := by linarith
      have h4 : W.s ^ (2 : ℝ) ≤ W.s ^ (2 + 3 * S.P.σ) := Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
      have h5 : (6 : ℝ) * 4 ^ n ≤ W.s ^ (2 : ℝ) := by
        rw [Real.rpow_two, hWs, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
        have : (0 : ℝ) < 4 ^ n := by positivity
        nlinarith
      simp only [one_mul]; linarith
    · rw [hclock, List.mem_singleton] at hr; subst hr
      refine le_trans ?_ (hdist j)
      unfold qAp; rw [hWs]; exact hn3
    · rw [hclock]
      have : gaps [t] = [] := by simp [gaps]
      rw [this]
      have : 0 ≤ W.s := by linarith
      simp only [List.map_nil, List.sum_nil]; positivity
  have hEL : 0 ≤ ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.width W ≤ 3 * W.s ^ S.P.ζ),
      T.width W * max 0 ((KP W (rcQ w t) T : ℝ) - (1 * S.P.C₀) * W.s ^ (2 * S.P.σ) * T.width W ^ 2) := by
    refine Finset.sum_nonneg fun T hT => mul_nonneg ?_ (le_max_left _ _)
    have := hwid T (Finset.mem_filter.1 hT).1
    linarith
  have hνH : |S.P.ν - 1| ≤ cH := hν.trans (min_le_left _ _)
  obtain ⟨R, hR, hG, y, hy, -⟩ := h8 S hS.toMOk S.P.h₀ 1 W W (rcQ w t) (rcW w t) {.x1lo} v |S.P.ν - 1| |S.P.ν - 1| |S.P.ν - 1| S.P.ζ _ 1 .open_
    hd.h0pos (by have := hd.h0pos; linarith) le_rfl one_le_two (by rw [hWs]; exact hn1) le_rfl hnear (by rw [← eB, hWs]; exact hn2) trivial
    ⟨_, Finset.mem_singleton_self _⟩ (Or.inl rfl) one_pos hEL hroot
    (fun T hT hf => ⟨T, hT, rfl, rfl, rfl, hT0 T hT hf, fun _ => rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩)
    (fun T hT => by
      have : nAdded W (rcQ w t) T = 0 := by unfold nAdded; rw [onTile_Q]; split_ifs <;> simp [rawA]
      rw [this]
      have := hd.h0pos
      unfold κad; push_cast; positivity)
    (fun b hb => by simp [Record.added, rcW, rawA, stdA] at hb)
    ⟨fun b hb hbf j _ => by
        simp only [rcW, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact hQs1.trans (hdist j),
      by
        simp only [rcW, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        intro h; exact absurd (by simp [rawA]) h,
      fun T hT hf hb => absurd hb (hgood T hT hf)⟩
    (fun T hT hf hb => absurd hb (hgood T hT hf)) hRB (fun f _ => hv f) hνH (fun f _ _ => hv f) (fun f _ _ => hv f)
  have hJ : (c.kk k).Cra * (|S.P.ν - 1| + S.P.h₀ + ((S.P.B : ℝ) ^ 2)⁻¹) ≤ (c.kk k).hstar := by
    refine anchors_ok hd (by have := hd.h0pos; linarith) ?_
    have h1 := hν.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    show c.Cra * |S.P.ν - 1| ≤ c.hstar / 2
    linarith
  have key := hG (fun i => -CB7 * (R.U i).s ^ 3) y fun s hs => ⟨fun i e he =>
    h7 S hS (R.U i) (R.recU i s) (R.vU i) _ e (hR.reg i).1 he ((hR.reg i).2.2.2 s hs) (hR.a i) (hR.reg i).2.1 hJ, fun i e he => hy s hs i e he⟩
  rw [zfree_zero] at key
  exact lower_zero key

/-- the list `Asm14R` of assumptions for Theorem D.14 is contradictory -/
theorem not_Asm14R {A : PriorPreds} {G14 : State → ℕ → Prop} (hfit : Pal.Fits P₀.B) (hN : 0 < Pal.N) {k : ℝ} (hk : KOk P₀ c k)
    (hS : ∀ δ > 0, ∃ S, SOk P₀ (c.kk k) S ∧ |S.P.ν - 1| ≤ δ) : ¬ FH.T.U.Asm14R A G14 P₀ c Pal :=
  fun h => not_D_8'_19 hfit hN hk hS h.d7 h.d8'
end main
end FH.V
#print axioms FH.V.not_D_8'_19
#print axioms FH.V.not_Asm14R
