/-
FH.R3_Out: **the condition on the only free datum of `FH.P.modelP D pref`** and what follows from it.
`PrefOut D rk pref`: at every slope, rate `g ∈ [0,1]` and stage the functions `pref F q μ m k y g` are the output of Part C (`FH.P.OutP`: path model, starting family, charts; the exact trace is the
DEFINITE trace `ZexP D` with centre `ν = 2m`), with constants of C.4 that belong to `F` and `q`.
PROVED: `c10_of`: Proposition C.10 on the abstract path model (`FH.C.C_10`) gives a function `Cf` such that `PrefOut Cf` implies `C10T` (C.10 for the prefix of Part G); `facts_of`: the facts of the proof of G.14, up to the evenness of
`log Z_d^+` in `b`. NOT shown: that a `pref` with `PrefOut` exists. No axioms, no `sorry`.
-/
import FH.P_All
import FH.W_All
import FH.Y_GCite
open MeasureTheory
noncomputable section
namespace FHGR.U.R3
open FHG FHGR.U FHGR.U.W FH.HI FH.P
variable [FHGR.U.Item3]

/-- **`pref` is the output of Part C.** ORDER: `C_v` (geometry) first; `C₄ ≥ Cf C_v`, where `Cf` (the constant of C.10) is given BEFORE `pref`, because the
stages read `C₄`; the constants of C.4 after `F` and `D_f, Λ, r₀, ε₀`; `R₀` large. The torus `d × J` of the
exact trace is any even torus with periods `≥ 200 R_i` (canonicity, C.11(d)) -/
def PrefOut (Cf : ℝ → ℝ) (D : Local) (rk : FHG.RankRule) (pref : Fix3 → Par → ℝ → ℝ → ℕ → Fld → ℝ → MPot) : Prop :=
  ∃ Cv : ℝ, 1 ≤ Cv ∧ ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ (C4 C₅ Cr : ℝ) (cst : ℝ → ℝ → ℝ → ℝ → FH.C.Cst) (t : Thr), Cf Cv ≤ C4 ∧
    ∀ q : Par, q.Ok F t → let c := cst q.Df q.Λ q.r₀ q.ε₀
      (c.Ok ∧ c.Cv = Cv ∧ c.C4 = C4) ∧ (c.ϱ = F.rh ∧ c.ν = F.νt ∧ c.Mt = F.M ∧ c.r₀ = q.r₀ ∧ c.ε₀ = q.ε₀ ∧ c.Clow = Clow) ∧
      ∀ μ m (S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (modelP D pref) F q S μ → Sub (modelP D pref) q.ε μ m → 0 ≤ g → g ≤ 1 →
        ∀ (d J : ℕ) (hor : Bool), Even d → Even J → 200 * Rj F q i ≤ d → 200 * Rj F q i ≤ J →
          Nonempty (OutP D (fun k y => pref F q μ m k y g) (fun k => LC rk (modelP D pref) F q μ m k g (q.Λ + 1) 1 Clow) q.ε μ (2 * m) d J g i c C₅ Cr q.R₀ hor)

omit [FHGR.U.Item3] in
theorem cx_le (y : Fld) : ‖FH.W.cx y‖ ≤ y.nm := by
  unfold Fld.nm
  have key : ∀ a : ℝ, a ^ 2 ≤ y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 → ‖(a : ℂ)‖ ≤ Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2) := fun a h => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_le_sqrt h
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h1 := sq_nonneg y.b1; have h2 := sq_nonneg y.b2; have h3 := sq_nonneg y.v; have h4 := sq_nonneg y.s
  fin_cases i
  · exact key _ (by linarith)
  · exact key _ (by linarith)
  · exact key _ (by linarith)
  · exact key _ (by linarith)

omit [FHGR.U.Item3] in
/-- **Proposition C.10 for the prefix of Part G, from C.10 on the path model** -/
theorem c10_of (hC : FH.C.C_10) : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} {rk : FHG.RankRule} {pref}, PrefOut Cf D rk pref → C10T rk (modelP D pref) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.W.pre_all (FH.W.C_10R_of hC) Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D rk pref} o => ?_⟩
  obtain ⟨Cv, hv, o⟩ := o
  have H := A Cv hv
  set C₄₀ := Cf Cv
  intro Clow hCl F hF hτ
  obtain ⟨C4, C₅, Cr, cst, t, h4, o⟩ := o Clow hCl F hF hτ
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G c then (H c C₅ Cr h.1 h.2.1 h.2.2).choose else 0
  refine ⟨27 * 13 ^ 6 * C4, fun a b r e => if 0 < (cst a b r e).cs then (cst a b r e).cs else 1, fun a b r e => by dsimp only; split_ifs with h <;> [exact h; exact one_pos],
    t.sup ⟨0, fun a b r e => R (cst a b r e), 1, one_pos⟩, fun q hq μ m S i g y hS hi hs g0 g1 hy hl => ?_⟩
  obtain ⟨⟨c1, c2, c3⟩, ⟨e1, e2, -, -, -, -⟩, o⟩ := o q hq.left
  set c := cst q.Df q.Λ q.r₀ q.ε₀
  have hG : G c := ⟨c1, c2, by rw [c3]; exact h4⟩
  have hR : R c ≤ q.R₀ := hq.right.R.2
  have hR' : R c = (H c C₅ Cr hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H c C₅ Cr hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have eR : ∀ k, c.Rj q.R₀ k = Rj F q k := fun k => by unfold FH.C.Cst.Rj Rj; rw [e1]
  -- a torus with large periods
  obtain ⟨n, hn⟩ := exists_nat_ge (200 * Rj F q i)
  have hn' : 200 * Rj F q i ≤ ((2 * n : ℕ) : ℝ) := hn.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨p⟩ := o μ m S i g hS hi hs g0 g1 (2 * n) (2 * n) y.hor (even_two_mul n) (even_two_mul n) hn' hn'
  have pre := H q.R₀ hR _ _ g i _ p.out hl
  have hy' : ‖FH.W.cx y‖ ≤ c.del q.R₀ (i + 1) := by
    refine (cx_le y).trans (hy.trans (le_of_eq ?_))
    show (if 0 < c.cs then c.cs else 1) / _ = c.cs / _
    rw [if_pos c1.s.1, eR]
  obtain ⟨β, b1, b2⟩ := FH.W.c17_of_out c1 (r1.trans hR) p.out (pre i (Nat.le_succ i)) (pre (i + 1) le_rfl) rfl hy'
  refine ⟨β, fun X h mk => ?_, fun z T hT => ?_⟩
  · rw [modelP_pref hs, modelP_pref hs]; exact b1 X h mk
  · have := b2 z T hT; rw [c3, eR, e2] at this; exact this

/-- NAMED: what is left of `Facts` (proof of G.14): `log Z_d^+` is even in the tilt `b` (reflections) -/
def EvenP (rk : FHG.RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ s₀ CK μ m (d J : ℕ), 0 < CK → 4 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → PotOkM q.ε₀ (Pref M F q μ d) → ∀ z, Pp M F q μ m d J ![-z 0, -z 1, z 2] = Pp M F q μ m d J z
theorem facts_of {D : Local} (hD : D.Good) {rk : FHG.RankRule} {pref} (h : EvenP rk (modelP D pref)) : FHGR.U.Y.Facts rk (modelP D pref) := by
  intro F hF hτ
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q hq s₀ CK μ m d J hC hd hH hΦ => ⟨fun v => ?_, cvx3 _ F q μ m d J hΦ.toPotOkM, h q hq s₀ CK μ m d J hC hd hH hΦ⟩⟩
  exact modelP_pin hD pref q μ m d J (by omega) (by have := hH.1.2.2.1; omega) v _
#print axioms c10_of
#print axioms facts_of
end FHGR.U.R3
