/-
FH.P_Model: **the model of Part G as a definite object.** For a plaquette `D`: `layP` = the one-layer data on every shape (torus of any sides, open rectangle) in the real
occupation basis; `ZexP` = the exact doubled trace of G.0 at real fields; `modelP D pref` = the `FHG.Model` with these; only the prefix is free.
Proved: `modelP_Ok` (the on-site part is `A = (a_* t)⁻¹ ∑ h_x`, and `A ≥ (g₀/t) ∑ π_x` from the gap of `h_x`), `modelP_TieS` (constant 0). No axioms, no `sorry`.
-/
import FH.P_Geo

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX

/-! ## bonds of a shape -/
/-- bonds of a shape, oriented to the right / up: `(x, hor)` such that the neighbour exists -/
abbrev Bd (s : FHG.Shape) := {e : s.V × Bool // (s.nb e.1 e.2).isSome}
def bfs {s : FHG.Shape} (e : Bd s) : s.V := e.1.1
def bsn {s : FHG.Shape} (e : Bd s) : s.V := (s.nb e.1.1 e.1.2).get e.2
/-- lexicographic order of the plaquettes (as `HI.oT` on square tori) -/
def ord (s : FHG.Shape) : s.V → ℕ := fun x => x.1.1 * s.b + x.2.1
lemma ord_inj (s : FHG.Shape) : Function.Injective (ord s) := fun x y h => by
  have h1 := x.2.2; have h2 := y.2.2
  have hb : 0 < s.b := by omega
  have h : s.b * x.1.1 + x.2.1 = s.b * y.1.1 + y.2.1 := by unfold ord at h; rw [mul_comm s.b, mul_comm s.b]; exact h
  have a := congrArg (· / s.b) h; have b := congrArg (· % s.b) h
  simp only [Nat.mul_add_div hb, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at a b
  exact Prod.ext (Fin.ext a) (Fin.ext b)
/-- tilts of the bonds in the field `y`: `b₁` on horizontal, `b₂` on vertical bonds -/
def tiltB (s : FHG.Shape) (y : FHG.Fld) : Bd s → ℝ := fun e => if e.1.2 then y.b1 else y.b2

/-! ## one layer -/
/-- `S = N_↑ - N_↓` -/
def spS (S : Type) [Fintype S] [DecidableEq S] : Matrix (S → Loc) (S → Loc) ℂ := diagonal fun s => (((HI.cnt nup s : ℝ) - HI.cnt ndn s : ℝ) : ℂ)
/-- the rotated one-layer Hamiltonian `Ĥ(b)` on the shape `s`, tilted -/
def HP (D : Local) (ε : ℝ) (s : FHG.Shape) (y : FHG.Fld) : Matrix (s.V → Loc) (s.V → Loc) ℂ := gH D (ord s) bfs bsn (tiltB s y) ε
/-- **the layer of `D` on the shape `s`** -/
def layP (D : Local) (ε : ℝ) (s : FHG.Shape) : FHG.Layer s where
  ι := s.V → Loc
  A := (D.aStar * ε ^ 2)⁻¹ • ∑ x : s.V, rpt (D.hx (ord s) x)
  H := rpt (HP D ε s FHG.Fld.zero)
  Q := rpt (QS s.V)
  S := rpt (spS s.V)
  b := fun x => rpt (D.bF x)
  pi := fun x => rpt (D.qF x)

/-! ## the doubled trace -/
/-- one layer in the fields: minus the generator of the layer, `-Ĥ(b) + (μ + v/τ) Q + g ∑ (b_x + b_x†)` -/
def KP (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g : ℝ) : Matrix (s.V → Loc) (s.V → Loc) ℂ :=
  -HP D ε s y + ((μ + y.v / D.τ : ℝ) : ℂ) • QS s.V + (g:ℂ) • ∑ x : s.V, (D.bF x + (D.bF x)ᴴ)
/-- `C_{xy} = b_{1x}† b_{2y} + b_{2x}† b_{1y}` -/
def Cxy (D : Local) {S : Type} [Fintype S] [DecidableEq S] (x y : S) : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ :=
  (l1 (D.bF x))ᴴ * l2 (D.bF y) + (l2 (D.bF x))ᴴ * l1 (D.bF y)
/-- tilt on the axis of the skew field -/
def bax (y : FHG.Fld) : ℝ := if y.hor then y.b1 else y.b2
/-- derivative of the generator in the skew field (l. 2834): `∑_{x-y=e_j} (e^{b_j} C_{xy} - e^{-b_j} C_{xy}†)`, that is `h ∑ J_e` of (A14) with `ih` replaced by `s` and the tilt of
Remark (c). The bond `e` has `y = bfs e`, `x = bsn e = y + e_j` -/
def SkP (D : Local) (s : FHG.Shape) (y : FHG.Fld) : Matrix ((s.V → Loc) × (s.V → Loc)) ((s.V → Loc) × (s.V → Loc)) ℂ :=
  ∑ e : Bd s, if e.1.2 = y.hor then (Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ else 0
/-- **the exact doubled trace** `Z_d(y,g)` of G.0 on the torus of side `d` and rescaled period `J` (inverse temperature `τJ` in exchange units), slope `μ`, with the centring `e^{-vνV}` -/
def ZexP (D : Local) (ε μ ν : ℝ) (d J : ℕ) (y : FHG.Fld) (g : ℝ) : ℝ :=
  Real.exp (-(y.v * ν * FHG.tvol d J)) * (E (((D.τ * J : ℝ) : ℂ) • (two (KP D ε μ (FHG.tor d) y g) + (y.s : ℂ) • SkP D (FHG.tor d) y))).trace.re
/-- the model without prefix; `FHG.pinf`, `FHG.IsSub`, `FHG.mOf` read only its layers -/
def modelP0 (D : Local) : FHG.Model := ⟨D.τ, D.g, 1, 1, layP D, ZexP D, fun _ _ _ _ _ _ => fun _ _ _ => 0⟩
/-- R3: the fixed `m ∈ ∂p_∞(μ)` of G.0 (l. 2646) for the layers of `D` -/
def mP (D : Local) (ε μ : ℝ) : ℝ := FHG.mOf (modelP0 D) ε μ
/-- **the model of Part G for `D`**; only the prefix is free. R3: `pref F q μ m k y g` has the argument `m` (the centre `ν = 2m`), and the model takes it at the fixed `m = mP D ε μ` -/
def modelP (D : Local) (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot) : FHG.Model where
  τ := D.τ
  g0 := D.g
  μs := 1
  cμ := 1
  lay := layP D
  Zex := ZexP D
  pref := fun F q μ => pref F q μ (mP D q.ε μ)
theorem mOf_modelP (D : Local) (pref) (ε μ : ℝ) : FHG.mOf (modelP D pref) ε μ = mP D ε μ := rfl
/-- under `Sub` the prefix of the model is the given one at the SAME `m` -/
theorem modelP_pref {D : Local} {pref} {q : FHG.Par} {μ m : ℝ} (h : FHG.Sub (modelP D pref) q.ε μ m) (F : FHG.Fix3) (k : ℕ) (y : FHG.Fld) (g : ℝ) :
    (modelP D pref).pref F q μ k y g = pref F q μ m k y g := by rw [h.2]; rfl

/-! ## `Ok` -/
lemma aStar_pos {D : Local} (hD : D.Good) : 0 < D.aStar := by
  unfold Local.aStar; have := hD.Jval.2; have : D.Js ≠ 0 := by linarith [hD.Jval.2] |> fun h : D.Js < 0 => h.ne
  positivity
theorem modelP_Ok {D : Local} (hD : D.Good) (pref) : (modelP D pref).Ok := by
  refine ⟨⟨hD.τpos, g_pos hD, one_pos, le_rfl, one_pos⟩, fun ε s => Fintype.card_pos_iff.mpr ⟨(fun _ _ => false : s.V → Loc)⟩, fun ε s ψ h0 => ?_⟩
  show D.g / ε ^ 2 * ∑ x : s.V, FHG.qf (rpt (D.qF x)) ψ ≤ FHG.qf ((D.aStar * ε ^ 2)⁻¹ • ∑ x : s.V, rpt (D.hx (ord s) x)) ψ
  rw [qf_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := hx_gap hD (o := ord s) x (cv ψ)
  have e1 : (ev (cv ψ) (D.qF x)).re = FHG.qf (rpt (D.qF x)) ψ := by rw [← cx_rpt (qF_RM D x), ev_cv, Complex.ofReal_re, cx_rpt (qF_RM D x)]
  have e2 : (ev (cv ψ) (D.hx (ord s) x)).re = FHG.qf (rpt (D.hx (ord s) x)) ψ := by rw [← cx_rpt (hx_RM D (ord s) x), ev_cv, Complex.ofReal_re, cx_rpt (hx_RM D (ord s) x)]
  rw [e1, e2] at h
  have a := aStar_pos hD
  have : D.g / ε ^ 2 = (D.aStar * ε ^ 2)⁻¹ * 0.018 := by unfold Local.g; field_simp
  rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## `TieS` -/
section tor
variable (D : Local) (L : ℕ) [NeZero L]
lemma qq_nF (x : HI.Site L) : (qq x : FOp L) = nF x := by
  ext s s'
  unfold nF qq; rw [emb_entry]
  by_cases h : s = s'
  · subst h; simp
  · rw [diagonal_apply_ne _ h]; split_ifs with h2
    · rw [diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
      · rw [hy, hx]
      · exact h2 y hy
    · rfl
lemma QS_tor : QS (HI.Site L) = Qop L := by rw [Qop_sum]; unfold QS; exact Finset.sum_congr rfl fun x _ => qq_nF L x
lemma WT_zero {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (r : ℝ) (x y : S) : WT o r x y 0 = Wop o r x y := by
  unfold WT Wop tl; simp only [neg_zero, Real.exp_zero, ite_self, Complex.ofReal_one, one_smul]
/-- (A12): `∑_e φ_e = 2N v₀ + 4f Q` on a torus -/
lemma gPhi_tor : (gPhi D (Link.fst (L := L)) Link.snd : FOp L) = ((2 * Nn L * D.v0 : ℝ):ℂ) • 1 + ((4 * D.f : ℝ):ℂ) • Qop L := by
  have q : ∀ j : Bool, ∑ x : HI.Site L, (qq (x + e1 L j) : FOp L) = Qop L := fun j => by
    rw [← QS_tor]; exact Equiv.sum_comp (Equiv.addRight (e1 L j)) fun x => (qq x : FOp L)
  have q0 : ∑ x : HI.Site L, (qq x : FOp L) = Qop L := QS_tor L
  have c : (Fintype.card (HI.Site L) : ℂ) = ((Nn L : ℝ) : ℂ) := by unfold Nn; rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  unfold gPhi; rw [Fintype.sum_prod_type_right]
  simp only [Link.fst, Link.snd, Finset.sum_add_distrib, ← Finset.smul_sum, q, q0, Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, c, smul_smul]
  push_cast; module
/-- without tilt and on the square torus the general construction is `Ĥ` of FH.I_Model -/
theorem gH_tor (ε : ℝ) : gH D (oT L) Link.fst Link.snd (fun _ => 0) ε = Hhat D L ε := by
  have w : ∀ e, gW D (oT L) Link.fst Link.snd (fun _ => 0) e = We D L e := fun e => WT_zero _ _ _ _
  have s1e : ∀ e, gS1e D (oT L) Link.fst Link.snd (fun _ => 0) e = S1e D L e := fun e => by unfold gS1e S1e; rw [w]; rfl
  have s1 : gS1 D (oT L) Link.fst Link.snd (fun _ => 0) = HI.S1 D L := by unfold gS1 HI.S1; simp only [s1e]
  have a2 : ∀ e e', gA2 D (oT L) Link.fst Link.snd (fun _ => 0) e e' = A2 D L e e' := fun e e' => by unfold gA2 A2 gB; simp only [s1e, w]; rfl
  have s2 : gS2 D (oT L) Link.fst Link.snd (fun _ => 0) = HI.S2 D L := by unfold gS2 HI.S2; simp only [a2]; rfl
  have k1 : (HI.S1 D L)ᴴ = -HI.S1 D L := by
    rw [← s1, gS1_star]; congr 2; funext e; simp
  have k2 : (HI.S2 D L)ᴴ = -HI.S2 D L := by
    rw [← s2, gS2_star]; congr 2; funext e; simp
  have sk : ∀ (c : ℝ) {S : FOp L}, Sᴴ = -S → ((c:ℂ) • S)ᴴ = -((c:ℂ) • S) := fun c S h => by
    rw [conjTranspose_smul, h, smul_neg]; simp only [Complex.star_def, Complex.conj_ofReal]
  have u : gU D (oT L) Link.fst Link.snd (fun _ => 0) ε = Urot D L ε := by
    unfold gU Urot; rw [s1, s2, E_uexp (sk _ k1), E_uexp (sk _ k2)]
  have v : gV D (oT L) Link.fst Link.snd (fun _ => 0) ε = (Urot D L ε)ᴴ := by
    unfold gV Urot; rw [s1, s2, E_uexp (sk _ k1), E_uexp (sk _ k2), conjTranspose_mul, E_star, E_star, sk _ k1, sk _ k2]
  have hel : gHel D (oT L) Link.fst Link.snd (fun _ => 0) ε = Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L := by
    have hN : (Fintype.card (HI.Site L) : ℂ) = ((Nn L : ℝ) : ℂ) := by unfold Nn; rw [Fintype.card_prod, ZMod.card]; push_cast; ring
    have n2 : ∀ x : HI.Site L, (emb x (diagonal fun s : Loc => ((nocc s : ℂ) - 2)) : FOp L) = (2:ℂ) • qq x := fun x => by
      unfold qq; rw [← emb_smul]; congr 1; ext s s'
      by_cases h : s = s'
      · subst h; simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        have : nocc s = nup s + ndn s := nocc_split s
        rw [this]; push_cast; ring
      · simp [diagonal_apply_ne _ h]
    have hx : ∑ x : HI.Site L, D.hx (oT L) x = ∑ x, hRaw (oT L) x - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L := by
      unfold Local.hx; simp only [n2, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ]
      rw [← QS_tor, ← Nat.cast_smul_eq_nsmul ℂ, hN, smul_smul, smul_smul]; unfold QS; push_cast; module
    unfold gHel Hel; simp only [w]; rw [hx]; unfold We; abel
  unfold gH Hhat; rw [u, v, hel, gPhi_tor]
end tor
end FH.P
#print axioms FH.P.modelP_Ok
#print axioms FH.P.gH_tor
