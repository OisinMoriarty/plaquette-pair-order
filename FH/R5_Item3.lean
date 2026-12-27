/-
FH.R5_Item3 (from FH.R4_Item3; NEW: `C4t`, `C4 ≥ C4t(…)`, `c_P` a multiple of `b₀`): **the class of admitted lists of constants, 0.8 item 3 with (D1), as a definite class** `item3 T`, and the proof that the constants can be chosen (`exF_T`).
`Tl` holds what is fixed BEFORE the list or during its choice: the constants `C_ra`, `C ≥ 12`, `c_P` of (D1) (they come from Part D and depend on nothing in the list) and four choice functions:
`h_*`, which may read only the constants chosen before it (`preH`: `C₁, C₂, η₀`, exponents), the lower bound of `C₀` (test 7), which may read what is chosen before `C₀` (`K` included), and the lower bound
of `ϱ`, which may read all of `Fixd` except `C_adm, C4, Cst, pst`. So `h_*` cannot depend on `h₀`, `𝖡`, `d`, `K`.
`d1_of`: every member of the class has constants `dc` of Part D with (D1) and exactly these `h_*, C_ra, C, c_P`. No axioms, no `sorry`.
-/
import FH.R3_ExF
import FH.R4_Item3
import FH.X_D3
open Filter Topology
noncomputable section
namespace FH.R5
open FH FHG
open FH.R4 (preH preC preR)

/-- what the constant `C'` of Theorem D.4 may read (l. 3139: "depending only on the microscopic units, the exponents and the fixed tolerances"; l. 3143: "does not depend on `K`, `D_f`, `Λ`, `r₀`, `ε₀`, `H`"):
`d, c_gap, K, C₀, C_adm, C4, …` are erased, `h₀`, `𝖡`, `η₀`, `C₁`, `C₂` and the exponents remain -/
def preD (X : FHG.Fixd) : FHG.Fixd := { X with P₀ := { X.P₀ with C₀ := 0, K := 0 }, d := 0, cgap := 0, Cadm := 0, C4 := 0, Cst := 0, pst := 0 }
/-- constants of (D1) and choice functions of 0.8 item 3 -/
structure Tl where
  Cra : ℝ
  Cgen : ℝ
  cP : ℝ
  hs : FHG.Fixd → ℝ
  C0t : FHG.Fixd → ℝ
  rt : FHG.Fixd → ℝ
  /-- the constant `C'` of Theorem D.4 -/
  C4t : FHG.Fixd → ℝ
structure Tl.Ok (T : Tl) : Prop where
  Cra : 1 ≤ T.Cra
  /-- `12`: the first clearing step of D.14 (`Core_fill14`) needs more than the `3` of line 3246 -/
  Cgen : 12 ≤ T.Cgen
  /-- R5: a positive multiple of `b₀` (`FH.S4.no_fit`: without this no constants of Part D fit); `b₀ ≤ c_P` follows -/
  cPm : ∃ k : ℕ, 0 < k ∧ T.cP = k * b₀
  hs : ∀ x, 0 < T.hs x
  /-- R7: Theorem D.4 is PROVED with the absolute constant `C' = 300` (`FH.R7.d4_proof`) -/
  C4 : ∀ x, 300 ≤ T.C4t x
theorem Tl.Ok.cP {T : Tl} (h : T.Ok) : (b₀ : ℝ) ≤ T.cP := by
  obtain ⟨k, k0, e⟩ := h.cPm
  rw [e]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast k0)
/-- **0.8, item 3 with (D1).** `Fix3.Ok`: Lemma 0.2 and (F2), `d ≤ 1/20`, `c_gap ≤ min(8d, 1/4)`, `K ≥ max(256, 8/d)` a power of two, `θ ≤ 1/8`, `C₂ ≥ 1`, `ϱ^{ν_t} < √2`, `Mν_t > 4`.
Not in the class, because the constants in them come later in `Assumed`: the conditions on `d` with `C_σ`, `C`, `C_bare`, the trace test for `K`, `C_adm`: these are hypotheses of `f20`, `f22` and conclusions of `exF_T`. -/
structure Itm (T : Tl) (F : Fix3) : Prop where
  ok : F.Ok
  h0le : F.X.P₀.h₀ ≤ 1 / 400
  hh : 16 * T.Cra * F.X.P₀.h₀ ≤ T.hs (preH F.X)
  hB : 8 * T.Cra * ((F.X.P₀.B : ℝ) ^ 2)⁻¹ ≤ T.hs (preH F.X)
  cB : T.Cgen * ((F.X.P₀.B : ℝ) ^ 2)⁻¹ ≤ F.X.P₀.h₀ / 4
  BcP : 32 * T.cP ≤ F.X.P₀.B
  Bdy : ∃ i, F.X.P₀.B = b₀ * 2 ^ i
  C0 : T.C0t (preC F.X) ≤ F.X.P₀.C₀
  /-- C.4 -/
  rho : 26800 ≤ F.rh
  rhoK : (F.X.P₀.K : ℝ) ≤ F.rh
  rhot : T.rt (preR F.X) ≤ F.rh
  /-- R5: `C4` is at least the constant of Theorem D.4 -/
  c4 : T.C4t (preD F.X) ≤ F.X.C4
/-- the class -/
def item3 (T : Tl) : FHGR.U.Item3 := ⟨Itm T, fun _ h => h.ok⟩

/-- `Fix3` with new `h₀, C₀, 𝖡, ϱ, ν_t, M, M₀, C4` -/
def upd (F : Fix3) (h0 C0 : ℝ) (B : ℕ) (r nt c4 : ℝ) : Fix3 :=
  { F with X := { F.X with P₀ := { F.X.P₀ with h₀ := h0, C₀ := C0, B := B }, C4 := c4 }, rh := r, νt := nt, M := 5 / nt, M₀ := 2 / nt }
theorem upd_ok {F : Fix3} (h : F.Ok) {h0 C0 r c4 : ℝ} {B b : ℕ} (h4 : 0 < c4) (h1 : 0 < h0) (h2 : 0 < C0) (hB : B = b₀ * 2 ^ b) (hr : 1 < r) : (upd F h0 C0 B r (Real.log 2 / (4 * Real.log r)) c4).Ok := by
  have x := h.x
  have l0 : 0 < Real.log r := Real.log_pos hr
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set nt := Real.log 2 / (4 * Real.log r) with hn
  have n0 : 0 < nt := by positivity
  refine ⟨⟨x.g1, x.g2, x.g3, x.g4, x.g5, x.g6, x.g7, x.g8, x.g9, x.g10, x.g11, x.g12, ⟨h1, h2, x.pos.2.2.1, x.pos.2.2.2.1, x.pos.2.2.2.2.1, x.pos.2.2.2.2.2.1, h4, x.pos.2.2.2.2.2.2.2⟩, x.dd, x.gap, x.kk, ⟨⟨2 ^ b, hB⟩, 8 + b, ?_⟩⟩, h.θ, h.g2, ⟨n0, hr, ?_, ?_, ?_, ?_⟩, h.cp⟩
  · show B = _; rw [hB, pow_add]; norm_num [b₀]
  · show r ^ nt < Real.sqrt 2
    rw [Real.rpow_def_of_pos (by linarith), Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_lt_exp.2 ?_
    have : Real.log r * nt = Real.log 2 / 4 := by rw [hn]; field_simp
    rw [this]; linarith
  · show 4 < 5 / nt * nt; rw [div_mul_cancel₀ _ n0.ne']; norm_num
  · show 1 < 2 / nt * nt; rw [div_mul_cancel₀ _ n0.ne']; norm_num
  · show 2 / nt ≤ 5 / nt; exact div_le_div_of_nonneg_right (by norm_num) n0.le

/-- **the constants of 0.8 item 3 can be chosen in the order of the text**: the field `exF` of FH.R3_All for the class `item3 T`, any `T` with `T.Ok`. Order in the proof: exponents; `h_* = T.hs(…)`; `h₀`; `𝖡`; `d`; `K`
(above any threshold that reads what is before it); `C₀`; `ϱ`; `ν_t`; `M`; `C_adm` -/
theorem exF_T {T : Tl} (hT : T.Ok) {τ : ℝ} (hτ : 0 < τ) : ∀ C1 A Cb : ℝ, 0 < C1 → 0 < A → 0 ≤ Cb → ∀ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) → ∀ η > 0, ∀ (Kt : FHG.Fixd → ℝ) (Cad : ℝ → ℝ),
    ∃ F : Fix3, @FHGR.U.Adm3 (item3 T) F ∧ F.X.P₀.τ = τ ∧ F.X.C₁ = C1 ∧ F.X.η₀ ≤ η ∧ Kt (FH.T.U.R3G.preK F.X) ≤ F.X.P₀.K ∧ Cad F.X.P₀.σ ≤ F.X.Cadm ∧
      F.X.d ≤ 1 / 20 ∧ A * F.X.d ≤ 1 / 4 ∧ A * F.X.d * max C1 Cb ≤ C1 / 4 ∧ Cσ F.X.P₀.σ * (1 + F.X.C₂) * F.X.d ^ F.X.P₀.σ ≤ F.X.C₂ / 4 := by
  intro C1 A Cb h1 hA hCb Cσ hCσ η hη Kt Cad
  -- the list of FH.R3_ExF gives the exponents; its constants before `h_*` do not depend on the thresholds for `K`
  set η₀ := min η (1 / 10) with hη₀
  set x := η₀ / 2 with hx
  let F₀ : Fix3 := FH.R3.Fx τ hτ η₀ x C1 1 0 0
  set H : ℝ := T.hs (preH F₀.X)
  have H0 : 0 < H := hT.hs _
  have a1 : 0 < T.Cra := one_pos.trans_le hT.Cra
  have a2 : 0 < T.Cgen := by linarith [hT.Cgen]
  -- `h₀`
  set h0 : ℝ := min (1 / 400) (H / (16 * T.Cra)) with hh0
  have h00 : 0 < h0 := lt_min (by norm_num) (by positivity)
  -- `𝖡`
  have tb : Tendsto (fun b : ℕ => ((b₀ * 2 ^ b : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun b => ?_) tendsto_id)
    have : b < 2 ^ b := Nat.lt_two_pow_self
    show b ≤ 256 * 2 ^ b; omega
  have tb2 : Tendsto (fun b : ℕ => (((b₀ * 2 ^ b : ℕ) : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_inv_atTop_zero).comp ((tendsto_pow_atTop two_ne_zero).comp tb)
  have ev : ∀ c a : ℝ, 0 < a → ∀ᶠ b : ℕ in atTop, c * (((b₀ * 2 ^ b : ℕ) : ℝ) ^ 2)⁻¹ ≤ a := fun c a ha => by
    have := tb2.const_mul c; rw [mul_zero] at this; exact this.eventually (ge_mem_nhds ha)
  obtain ⟨b, b1, b2, b3⟩ := ((ev (8 * T.Cra) H H0).and ((ev T.Cgen (h0 / 4) (by positivity)).and (tb.eventually_ge_atTop (32 * T.cP)))).exists
  have e0 : 0 < η₀ := lt_min hη (by norm_num)
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 / 20 := by have : η₀ ≤ 1 / 10 := min_le_right _ _; show η₀ / 2 ≤ _; linarith
  set s := x * (x / 20 / (1 - x)) / 8000 with hs
  have s0 : 0 < s := by have : 0 < 1 - x := by linarith
                        positivity
  -- `d`
  have t1 : Tendsto (fun m : ℕ => ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t2 : Tendsto (fun m : ℕ => (((1 : ℝ) / 2) ^ m) ^ s) atTop (𝓝 0) := by
    have := t1.rpow_const (p := s) (Or.inr s0.le); rwa [Real.zero_rpow s0.ne'] at this
  have ev' : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝 0) → ∀ {c a : ℝ}, 0 < a → ∀ᶠ m in atTop, c * u m ≤ a := by
    intro u hu c a ha
    have := hu.const_mul c; rw [mul_zero] at this; exact this.eventually (ge_mem_nhds ha)
  obtain ⟨m, m1, m2, m3, m4⟩ := ((ev' t1 (c := 1) (show (0 : ℝ) < 1 / 20 by norm_num)).and ((ev' t1 (c := A) (show (0 : ℝ) < 1 / 4 by norm_num)).and
    ((ev' t1 (c := A * max C1 Cb) (show 0 < C1 / 4 by positivity)).and (ev' t2 (c := Cσ s * (1 + 1)) (show (0 : ℝ) < 1 / 4 by norm_num))))).exists
  rw [one_mul] at m1
  -- `K`, `C₀`, `ϱ`; `C_adm` depends on `σ` only
  set Ca : ℝ := max 1 (Cad s)
  let G0 : ℝ → ℕ → ℝ → ℝ → Fix3 := fun c4 k C0 r => upd (FH.R3.Fx τ hτ η₀ x C1 Ca m k) h0 C0 (b₀ * 2 ^ b) r (Real.log 2 / (4 * Real.log r)) c4
  -- `C4`, from the constants before `d` and `K`
  set c4 : ℝ := max 1 (T.C4t (preD (G0 0 0 0 0).X))
  let G := G0 c4
  set k0 := Kt (FH.T.U.R3G.preK (G 0 0 0).X)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually_ge_atTop (max (max 256 (8 / (1 / 2) ^ m)) k0)).exists
  set C0 : ℝ := max 1 (T.C0t (preC (G k 0 0).X))
  set r : ℝ := max 26800 (max ((2 ^ k : ℕ) : ℝ) (T.rt (preR (G k C0 0).X)))
  have r1 : (26800 : ℝ) ≤ r := le_max_left _ _
  have ok := FH.R3.Fx_ok hτ (C1 := C1) (Ca := Ca) x0 x1 (show x < η₀ by show η₀ / 2 < η₀; linarith) h1 (by positivity) m1 ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hk))
  have ok' : (G k C0 r).Ok := upd_ok ok (one_pos.trans_le (le_max_left _ _)) h00 (one_pos.trans_le (le_max_left _ _)) rfl (by linarith)
  have good : Itm T (G k C0 r) := {
    ok := ok'
    h0le := min_le_left _ _
    hh := by
      show 16 * T.Cra * h0 ≤ H
      have : h0 ≤ H / (16 * T.Cra) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity), mul_comm] at this
    hB := b1
    cB := b2
    BcP := b3
    Bdy := ⟨b, rfl⟩
    C0 := le_max_right _ _
    rho := r1
    rhoK := (le_max_left _ _).trans (le_max_right _ _)
    rhot := (le_max_right _ _).trans (le_max_right _ _)
    c4 := le_max_right _ _ }
  refine ⟨G k C0 r, by unfold FHGR.U.Adm3; exact good, rfl, rfl, min_le_left _ _, ?_, le_max_right _ _, m1, m2, ?_, m4⟩
  · show k0 ≤ ((2 ^ k : ℕ) : ℝ)
    push_cast; exact (le_max_right _ _).trans hk
  · refine le_trans (le_of_eq ?_) m3
    show A * (1 / 2) ^ m * max C1 Cb = _; ring

/-- what `partD` may choose: constants `dc` of Part D that agree with the class -/
structure Fit (T : Tl) (F : Fix3) (dc : DConst) : Prop where
  hs : dc.hstar = T.hs (preH F.X)
  Cra : dc.Cra = T.Cra
  Cgen : dc.Cgen = T.Cgen
  cP : dc.cP = T.cP
/-- **the class is compatible with `DIn.d1`**: every member, with every `C_s, p_*`, has constants `dc` that fit, satisfy (D1) as `DIn` states it, and the glue fields `cg, cμ, mp` -/
theorem d1_of {T : Tl} (hT : T.Ok) {F : Fix3} (hF : Itm T F) (Cs ps Cp : ℝ) : ∃ dc : DConst, Fit T F dc ∧ D1 { (FH.T.XF F Cs ps).P₀ with ν := 1 } dc ∧
    dc.cgap = (FH.T.XF F Cs ps).cgap ∧ (FH.T.XF F Cs ps).Cst ≤ dc.cμ ∧ (FH.T.XF F Cs ps).pst + (FH.T.XF F Cs ps).Cst + Cp ≤ dc.Mp := by
  have g : F.X.cgap ≤ 1 / 4 := hF.ok.x.gap.2.trans (min_le_right _ _)
  refine ⟨⟨T.hs (preH F.X), T.Cra, T.Cgen, T.cP, 4 * F.X.P₀.B + 4 * T.cP, F.X.cgap, Cs, ps + Cs + Cp, 10, 16⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, le_rfl, le_rfl⟩
  exact ⟨hF.ok.x.pos.1, hF.ok.x.pos.2.1, hT.hs _, hT.Cra, by have := hT.Cgen; show (6 : ℝ) ≤ T.Cgen; linarith, hF.h0le, by show |(1 : ℝ) - 1| ≤ _; norm_num, hF.hh, hF.hB, hF.cB, hF.BcP, hT.cP, hF.Bdy, le_rfl, ⟨hF.ok.x.gap.1, g⟩, le_rfl⟩
/-- an admissible choice of tolerances: `C_ra = 1`, `C = 12`, `c_P = b₀`, `h_* = 1/4` -/
theorem tl_ex : (⟨1, 12, b₀, fun _ => 1 / 4, fun _ => 1, fun _ => 1, fun _ => 300⟩ : Tl).Ok := ⟨le_rfl, le_rfl, ⟨1, one_pos, by simp⟩, fun _ => by norm_num, fun _ => le_rfl⟩
#print axioms exF_T
#print axioms d1_of
end FH.R5
