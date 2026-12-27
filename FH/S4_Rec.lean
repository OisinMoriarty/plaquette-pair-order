/-
FH.S4_Rec (checker S4): records with NONZERO anchors for `InhPorts`, `PinSlots`, `CoreRec`, `CellRecOk`; the extreme data of `Hz`; and: the class `item3 T` contains, with `F`, every list with another `C4 > 0`.
No axioms, no `sorry`.
-/
import FH.S4_Ex
import FH.R4_Struct
import FH.R4_Item3
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
variable {i n e κ : ℕ} {q g : ℤ} {P : Params} {h : ℝ}
/-- interior cells satisfy `InhPorts` with `a = |q|/𝖡²`, `C_m = 4` -/
theorem inh (hz : Hz i n e κ q g P h) (hh0 : 0 ≤ P.h₀) {ts : Fin (2 ^ e) → ℝ} (hts : ts ∈ SL e) {k : Ix} (hk : k.Ok e) (hI : II e k = ∅)
    (hg : (hh i n : ℝ) ^ (-(4 : ℝ)) ≤ 1 / 48) : InhPorts P 4 (Aq i q) (cel i n k) (rc2 i n e κ q g ts k) := by
  have R := regular2 hz hts hk hI
  have L : ∀ T ∈ allTiles P.B (cel i n k), 0 ≤ T.width (cel i n k) * Real.log (2 + T.width (cel i n k)) := fun T hT => by
    rw [hz.hy.B] at hT
    have a := width_cel k hT
    have : (0 : ℝ) ≤ gB i := Nat.cast_nonneg _
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have ac : (rc2 i n e κ q g ts k).acts = (rc i n e κ ts k).acts := by unfold rc2; dsimp only; rw [pn0 hI, List.append_nil]
  refine ⟨R.wf, R.half, R.net, R.par, fun T hT => ?_, fun T hT _ => ?_, fun T hT _ hf => ?_, fun b hb m _ => ?_, ?_⟩
  · have l := L T hT
    rw [hz.hy.B] at hT
    have a := flux2 hz ts hk hT (notB (e := e) (by rw [hI]; simp))
    have b := abs_sub_abs_le_abs_sub (flux P (cel i n k) (rc2 i n e κ q g ts k) T) (an i q T.f * T.width (cel i n k) ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (T.width (cel i n k)))] at b
    have c := mul_le_mul_of_nonneg_right (an_le (i := i) (q := q) T.f) (sq_nonneg (T.width (cel i n k)))
    linarith
  · have l := L T hT
    have a : (KP (cel i n k) (rc2 i n e κ q g ts k) T : ℝ) ≤ 2 := by
      have : KP (cel i n k) (rc2 i n e κ q g ts k) T ≤ (rc2 i n e κ q g ts k).acts.length := (on_sub _ _ _).length_le
      rw [ac] at this
      have b : (rc i n e κ ts k).acts.length ≤ 2 := by unfold rc; dsimp only; split_ifs <;> simp
      exact_mod_cast this.trans b
    have : 0 ≤ (Aq i q + 6 * ((P.B : ℝ) ^ 2)⁻¹) * T.width (cel i n k) ^ 2 := by have := Aq0 (i := i) (q := q); positivity
    linarith
  · rw [hz.hy.B] at hT; exact mob hz ts hk hT hf
  · refine hg.trans ?_
    rw [ac] at hb
    obtain ⟨⟨-, kc⟩, h⟩ := mem_rc hb
    rw [hz.hy.B, ll_c, cel_tp i n k n m le_rfl, kc]
    have hk1 := hk.1
    have : 1 / 2 + 1 / 48 ≤ b.t ∧ b.t ≤ 1 := by rcases h with rfl | rfl <;> [exact tm_rng hts k.a (by omega); exact tm_rng hts (k.a + 1) (by omega)]
    simpa using pl_far (g := gB i) gB_ge this.1 this.2 m
  · refine R.site.imp fun h1 h2 => ?_
    refine hg.trans (le_trans ?_ (h1 h2)); norm_num [pal2, mkPal]

/-- the root record without the pins -/
def rr0 (i n e κ : ℕ) (q g : ℤ) : Record := ⟨wq i n e q g, wq i n e q 0, (rr i n e κ).acts⟩
/-- **`PinSlots`**: the two pins of `rr2` as slots `[7/8, 7/8+1/L]`, `[15/16, 15/16+1/L]` -/
theorem pinSlots (hz : Hz i n e κ q g P h) (hκ : κ < 2 ^ e) : PinSlots P 1 (QQ i n e) (rr0 i n e κ q g) ![(pA i n κ).u, (pB i n κ).u] (fun _ => .x1lo) ![7 / 8, 15 / 16] := by
  have r := LL_rpow (i := i) (n := n) (e := e)
  have gg := gB_ge (i := i)
  have l1 : 256 ≤ LL i n e := gg.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have l1r : (256 : ℝ) ≤ LL i n e := by exact_mod_cast l1
  have p0 : 0 < (QQ i n e).s ^ (-(1 : ℝ)) := by have := QQ1 (i := i) (n := n) (e := e); positivity
  have cl : (rr0 i n e κ q g).clock = [1 / 2 + 1 / 48, 1] := rr_clock (i := i) (n := n) (e := e) (κ := κ)
  have t0 : (QQ i n e).t0 = 1 / 2 := rfl
  have t1 : (QQ i n e).t1 = 1 / 2 + (LL i n e : ℕ) := rfl
  have xs : ((0, ((κ * hh i n : ℕ) : ℤ) + 8) : Site) ∈ (QQ i n e).sites := by
    refine cel_sub (k := ⟨0, κ, 0⟩) ⟨by positivity, hκ, by positivity⟩ ?_
    have := hh_ge (i := i) (n := n); rw [mem_cel]; push_cast; omega
  have rng : ∀ j : Fin 2, ∀ t ∈ Set.Icc ((![7 / 8, 15 / 16] : Fin 2 → ℝ) j) ((![7 / 8, 15 / 16] : Fin 2 → ℝ) j + (QQ i n e).s ^ (-(1 : ℝ))), 7 / 8 ≤ t ∧ t ≤ 1 - 1 / 48 := fun j t ht => by
    obtain ⟨a, b⟩ := ht; fin_cases j <;> simp at a b <;> simp at r <;> constructor <;> linarith
  refine ⟨fun j => by fin_cases j <;> rfl, fun j => by fin_cases j <;> exact xs, fun j => ?_, fun j t _ => ?_, fun j j' hj => ?_, fun j t ht c hc => ?_, fun j t ht m _ => ?_⟩
  · rw [t0, t1]; fin_cases j <;> simp <;> simp at r <;> constructor <;> linarith
  · fin_cases j <;> simp [faceDepth, pA, pB, Fin.exBox]
  · have : 2 * (QQ i n e).s ^ (-(1 : ℝ)) ≤ 1 / 16 := by
      have : (QQ i n e).s ^ (-(1 : ℝ)) ≤ 1 / 256 := by
        show ((LL i n e : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ _
        rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) l1r
      linarith
    refine this.trans ?_
    fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hj | (norm_num [abs_of_neg])
  · obtain ⟨a, b⟩ := rng j t ht
    rw [cl] at hc; refine r.trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [le_abs] <;> [left; right] <;> linarith
  · obtain ⟨a, b⟩ := rng j t ht
    refine r.trans ?_
    rw [hz.hy.B, ll_Q]
    have := Q_tp i n e 0 n m le_rfl
    simp only [zero_mul, zero_add, Nat.cast_zero, Nat.sub_self, pow_zero, mul_one] at this
    rw [this]; exact pl_far gB_ge (by linarith) (by linarith) m

/-! ## velocity `(0, 0, q/(a𝖡²))` -/
def vv (i : ℕ) (q : ℤ) (a : ℝ) : V3_D := ![0, 0, q / (gB i : ℝ) ^ 2 / a]
theorem vv_dot {a : ℝ} (ha : a ≠ 0) (f : Face) : a * f.dot (vv i q a) = an i q f := by
  cases f <;> simp [Face.dot, vv, an] <;> field_simp
def r1 (i n e : ℕ) (q : ℤ) : Record := ⟨wq i n e q 0, wq i n e q 0, []⟩
theorem fl1 (hν : P.ν = 1) (hz : Sz i q 0) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : flux P (cel i n k) (r1 i n e q) T = an i q T.f * T.width (cel i n k) ^ 2 := by
  have on : onTile (cel i n k) (r1 i n e q) T = [] := rfl
  unfold flux
  cases hf : T.f <;> dsimp only <;> rw [on]
  all_goals first
    | (simp [sumDn, an]; done)
    | (have := wq0 hz hk hT (by rw [hf]; rfl)
       simp only [r1]; rw [hν, one_mul, this]; simp [sumDn, an])
theorem gd1 (hν : P.ν = 1) (hz : Sz i q 0) (hq : |(q : ℝ)| ≤ h * (gB i : ℝ) ^ 2) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) : ¬ Bad P h (cel i n k) (r1 i n e q) T := by
  have p : (0 : ℝ) < gB i := by exact_mod_cast gB_pos i
  have b1 : Aq i q * T.width (cel i n k) ^ 2 ≤ h * T.width (cel i n k) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); unfold Aq; rw [div_le_iff₀ (by positivity)]; exact hq
  have w2 := sq_nonneg (T.width (cel i n k))
  have on : onTile (cel i n k) (r1 i n e q) T = [] := rfl
  unfold Bad; by_cases hf : T.f.temporal = true
  · rw [if_pos hf]; dsimp only; rw [show (if T.f = .tlo then (r1 i n e q).wlo else (r1 i n e q).whi) = wq i n e q 0 by split_ifs <;> rfl]
    rintro (h' | h' | h')
    · rw [hν, one_mul, wq0 hz hk hT hf, abs_mul, abs_of_nonneg w2] at h'
      have : |(q : ℝ) / (gB i : ℝ) ^ 2| = Aq i q := by unfold Aq; rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (gB i : ℝ) ^ 2)]
      rw [this] at h'; linarith
    · rw [fl1 hν hz hk hT, abs_mul, abs_of_nonneg w2] at h'
      have := mul_le_mul_of_nonneg_right (an_le (i := i) (q := q) T.f) w2; linarith
    · exact h' (wq_cel hz hk hT hf).2.2
  · rw [if_neg hf, on]; rintro ⟨θ, h' | h'⟩ <;> · simp [sumDn] at h'; have := Aq0 (i := i) (q := q); nlinarith [mul_nonneg this w2]
open Classical in
/-- **`CoreRec` with `v ≠ 0`**: `v = (0,0,q/(a𝖡²))`, exact fluxes, all tiles good -/
theorem coreRec1 (hν : P.ν = 1) (hB : P.B = gB i) (hz : Sz i q 0) (hq : |(q : ℝ)| ≤ P.h₀ * (gB i : ℝ) ^ 2) (hC : 0 ≤ P.C₀) (he : 5 ≤ e) {a : ℝ} (ha : a ≠ 0) {ω : ℝ} (hω : 0 ≤ ω) :
    X.CoreRec P a ω (vv i q a) (QQ i n e) e he (r1 i n e q) := by
  have s0 : 0 ≤ (QQ i n e).s := zero_le_one.trans QQ1
  have cl : (r1 i n e q).clock = [] := rfl
  have mem : ∀ p ∈ coreTiles P (QQ i n e) e, ∃ k : Ix, k.Ok e ∧ p.1 = cel i n k ∧ p.2 ∈ allTiles (gB i) (cel i n k) := fun p hp => by
    unfold coreTiles at hp
    obtain ⟨q', hq', hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
    have q1 := (Finset.mem_filter.1 hq').1
    simp only [Finset.mem_product, Finset.mem_range] at q1
    have hk : (⟨q'.1, q'.2.1, q'.2.2.1⟩ : Ix).Ok e := ⟨q1.1, q1.2.1, q1.2.2.1⟩
    have E := sub_cel (i := i) (n := n) hk
    refine ⟨_, hk, E, ?_⟩
    have := (Finset.mem_filter.1 hT).1
    rw [hB] at this; rw [← E]; exact this
  have gd : ∀ p ∈ coreTiles P (QQ i n e) e, ¬ Bad P P.h₀ p.1 (r1 i n e q) p.2 := fun p hp => by
    obtain ⟨k, hk, e1, e2⟩ := mem p hp; rw [e1]; exact gd1 hν hz hq hk e2
  have kp : ∀ (Q : Box) T, KP Q (r1 i n e q) T = 0 := fun _ _ => rfl
  refine ⟨fun a ha => by simp [r1] at ha, by simp [netCount, r1, sumDn], by simp [netParity, r1], ?_⟩
  exact {
    wf := fun a ha => by simp [r1] at ha
    t2 := by rw [Finset.sum_eq_zero fun p _ => kp _ _]; push_cast; positivity
    t3 := by rw [cl]; simp
    t4 := by rw [cl]; simp [gaps]; positivity
    t6a := fun p hp hb => absurd hb (gd p hp)
    t6b := by
      rw [Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 (gd p (Finset.mem_filter.1 hp).1)]; positivity
    t7 := by
      rw [Finset.sum_eq_zero fun p hp => by
        rw [kp]
        have : 0 ≤ P.C₀ * (QQ i n e).s ^ (2 * P.σ) * p.2.width p.1 ^ 2 := by positivity
        rw [max_eq_left (by push_cast; linarith), mul_zero]]
      positivity
    trace := by
      rw [Finset.sum_eq_zero fun p hp => by
        obtain ⟨k, hk, e1, e2⟩ := mem p hp
        have w : p.2.width p.1 ≠ 0 := by rw [e1]; have := width_cel k e2; have := gB_pos i; have : (0 : ℝ) < gB i := by exact_mod_cast this
                                         linarith
        rw [vv_dot ha, e1, fl1 hν hz hk e2, ← e1, mul_div_assoc, div_self (pow_ne_zero 2 w), mul_one, sub_self]; simp [hfun]]
      positivity }

/-- **the extreme data**: `h₀ = 1/400`, `𝖡 = 8192` (the least value allowed by `32c_P ≤ 𝖡`, `c_P ≥ b₀`), anchors `167772/𝖡²` (the largest integer below `h₀𝖡²`), bad tile with the largest count `|P|+𝖡²/2` of a palette word -/
theorem hz_ext (n : ℕ) (hn : 1 ≤ n) (hq : qAp (exP 1 0 one_pos) (LL 5 n 2) ≤ 1 / 48) (κ : ℕ) : Hz 5 n 2 κ 167772 33386660 (exP 1 0 one_pos) (exP 1 0 one_pos).h₀ := by
  refine ⟨hy_ex n (by norm_num) hq κ, ?_, hn, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [exP, gB, abs_of_pos]

/-! ## the class does not restrict `C4` -/
def setC4 (F : FHG.Fix3) (c : ℝ) : FHG.Fix3 := { F with X := { F.X with C4 := c } }
theorem itm_C4 {T : R4.Tl} {F : FHG.Fix3} (hF : R4.Itm T F) {c : ℝ} (hc : 0 < c) : R4.Itm T (setC4 F c) := by
  obtain ⟨ok, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hF
  refine ⟨?_, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨x, h2, h3, h4, h5⟩ := ok
  refine ⟨?_, h2, h3, h4, h5⟩
  constructor <;> first | exact ⟨x.pos.1, x.pos.2.1, x.pos.2.2.1, x.pos.2.2.2.1, x.pos.2.2.2.2.1, x.pos.2.2.2.2.2.1, hc, x.pos.2.2.2.2.2.2.2⟩ | exact x.bb | (first | exact x.g1 | exact x.g2 | exact x.g3 | exact x.g4 | exact x.g5 | exact x.g6 | exact x.g7 | exact x.g8 | exact x.g9 | exact x.g10 | exact x.g11 | exact x.g12 | exact x.dd | exact x.gap | exact x.kk)
/-- **with `F` the class contains `F` with any other `C4 > 0`**, so the field `d4` asks Theorem D.4 with an arbitrarily small constant -/
theorem adm_C4 {T : R4.Tl} {F : FHG.Fix3} (hF : @FHGR.U.Adm3 (R4.item3 T) F) {c : ℝ} (hc : 0 < c) : @FHGR.U.Adm3 (R4.item3 T) (setC4 F c) ∧ (setC4 F c).X.C4 = c := by
  unfold FHGR.U.Adm3 at hF ⊢; exact ⟨itm_C4 hF hc, rfl⟩
#print axioms inh
#print axioms pinSlots
#print axioms coreRec1
#print axioms hz_ext
#print axioms adm_C4
end FH.S4
