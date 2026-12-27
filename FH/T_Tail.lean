/-
FH.T_Tail: how the parts fit. Change of the reference potential between sides (B.D5 "Tails", l. 564-566 of v22), proved for the kernels of F_Defs.
Part F writes S-prior with ONE potential at all sides (`SPrior`, `c.Φ`); Part G and Part J give the assertions at side `s` for the prefix of side `s`
(`FHGR.LocAt`, `Pref … s`). The two do not fit as they stand: between them lies a loss `τ_s`. Here: the loss lemma, the assertions with an explicit
loss (`AssertFt`, `AssertPt`, `LowerAtt`; loss `0` is the original), and S-prior with losses (`SPriort`), which is what the induction supplies.
No axioms, no `sorry`.
-/
import FH.FR_Stmt2
import FH.F_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH

/-! ## Loss lemma -/
/-- `Φ` and `Φ'` differ by at most `τ` on every cube of side `s`: every exterior, every marks, every history (B.D5, "changes the log of any kernel") -/
def TailLe (Φ Φ' : MPot) (s τ : ℝ) : Prop := ∀ (Q : Box) (ext : ExtM) (m : Marks) (h : History), Q.IsCube → Q.s = s →
  |PhiOnM Φ Q ext m h - PhiOnM Φ' Q ext m h| ≤ τ
theorem TailLe.symm {Φ Φ' : MPot} {s τ : ℝ} (h : TailLe Φ Φ' s τ) : TailLe Φ' Φ s τ := fun Q e m x a b => by rw [abs_sub_comm]; exact h Q e m x a b
theorem TailLe.refl (Φ : MPot) (s : ℝ) : TailLe Φ Φ s 0 := fun Q e m x _ _ => by simp
theorem TailLe.mono {Φ Φ' : MPot} {s τ τ' : ℝ} (h : TailLe Φ Φ' s τ) (ht : τ ≤ τ') : TailLe Φ Φ' s τ' := fun Q e m x a b => (h Q e m x a b).trans ht

theorem weight_tail (P : Params) (g : ℝ) (b : Fin 3 → ℝ) {φ φ' : History → ℝ} {τ : ℝ} (h : ∀ x, φ x ≤ φ' x + τ) (Q : Box) (w w' : Word)
    (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b φ Q w w' pres ts ev ≤ er (Real.exp τ) * weight P g b φ' Q w w' pres ts ev := by
  unfold weight
  dsimp only
  split_ifs with hc
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    set A := ∏ i, amplitude P g (ev i)
    set x := P.τ * P.μ * occupation Q w (allActs pres ts ev) + ∑ i, b i * current P Q ev (occupation Q w (allActs pres ts ev)) i
    have h1 := h ⟨w, allActs pres ts ev⟩
    rcases le_total 0 A with hA | hA
    · refine ENNReal.ofReal_le_ofReal ?_
      have : Real.exp (x + φ ⟨w, allActs pres ts ev⟩) ≤ Real.exp τ * Real.exp (x + φ' ⟨w, allActs pres ts ev⟩) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      calc A * Real.exp (x + φ ⟨w, allActs pres ts ev⟩) ≤ A * (Real.exp τ * Real.exp (x + φ' ⟨w, allActs pres ts ev⟩)) := mul_le_mul_of_nonneg_left this hA
        _ = _ := by ring
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA (Real.exp_pos _).le)]; exact zero_le _
  · simp

theorem kernelF_tail (P : Params) (g : ℝ) (b : Fin 3 → ℝ) {φ φ' : History → ℝ} {τ : ℝ} (h : ∀ x, φ x ≤ φ' x + τ) (Q : Box) (w w' : Word)
    (pres : List Timed) (f : FreeList → ℝ≥0∞) :
    kernelF P g b φ Q w w' pres f ≤ er (Real.exp τ) * kernelF P g b φ' Q w w' pres f := by
  unfold kernelF
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ts => ?_
  rw [← mul_assoc]
  exact mul_le_mul' (weight_tail P g b h Q w w' pres ts ev) le_rfl

section
variable {Φ Φ' : MPot} {s τ : ℝ} (ht : TailLe Φ Φ' s τ) {Q : Box} (hc : Q.IsCube) (hs : Q.s = s)
include ht hc hs
theorem phi_le (ext : ExtM) (m : Marks) (x : History) : PhiOnM Φ Q ext m x ≤ PhiOnM Φ' Q ext m x + τ := by
  have := (abs_le.1 (ht Q ext m x hc hs)).2; linarith
theorem zoF_tail (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (lam : Record) (f : FreeList → ℝ≥0∞) :
    ZoF P g b Φ ext Q lam f ≤ er (Real.exp τ) * ZoF P g b Φ' ext Q lam f :=
  kernelF_tail P g b (phi_le ht hc hs ext []) Q _ _ _ f
theorem zw_tail (rk : RankRule) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (lam : Record) (G : Graph) (H : ℝ≥0∞) (Fl : List Flag)
    (f : FreeList → ℝ≥0∞) : Zw rk P g b Φ ext Q lam G H Fl f ≤ er (Real.exp τ) * Zw rk P g b Φ' ext Q lam G H Fl f := by
  unfold Zw ZG
  have := kernelF_tail P g b (phi_le ht hc hs ext G.marks) Q lam.wlo lam.whi (presG Q lam G)
    (fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod * f fl)
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl this)).trans (le_of_eq (by ring))
end

theorem logZ_exp_mul (τ : ℝ) (Z : ℝ≥0∞) : logZ (er (Real.exp τ) * Z) = (τ : EReal) + logZ Z := by
  have e0 : er (Real.exp τ) ≠ 0 := by simpa using Real.exp_pos τ
  unfold logZ
  rcases eq_or_ne Z 0 with rfl | h0
  · simp
  rcases eq_or_ne Z ⊤ with rfl | h1
  · rw [ENNReal.mul_top e0]; simp
  · have a : er (Real.exp τ) * Z ≠ 0 := mul_ne_zero e0 h0
    have b : er (Real.exp τ) * Z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1
    rw [if_neg a, if_neg b, if_neg h0, if_neg h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (ENNReal.toReal_pos h0 h1).ne', Real.log_exp, EReal.coe_add]
theorem upper_tail {Z Z' : ℝ≥0∞} {x τ : ℝ} (h : Z' ≤ er (Real.exp τ) * Z) (hu : upper Z x) : upper Z' (x + τ) := by
  have h1 := (logZ_mono h).trans_eq (logZ_exp_mul τ Z)
  refine h1.trans ?_
  rw [add_comm x τ, EReal.coe_add]; exact add_le_add_left hu _
theorem low_tail {Z Z' : ℝ≥0∞} {x τ : ℝ} {y : EReal} (h : Z ≤ er (Real.exp τ) * Z') (hl : (x : EReal) ≤ logZ Z + y) :
    ((x - τ : ℝ) : EReal) ≤ logZ Z' + y := by
  have h1 := (logZ_mono h).trans_eq (logZ_exp_mul τ Z')
  have h2 : (x : EReal) ≤ (τ : EReal) + (logZ Z' + y) := by rw [← add_assoc]; exact hl.trans (add_le_add_right h1 _)
  have h3 := add_le_add_left h2 ((-τ : ℝ) : EReal)
  rw [← add_assoc, ← EReal.coe_add, ← EReal.coe_add] at h3
  simpa [sub_eq_neg_add] using h3

/-! ## Assertions with a loss -/
section
variable (rk : RankRule) (X : Fixd) (P : Params) (Λ r₀ : ℝ) (Φ : MPot) (τ s : ℝ)
/-- (F3) with exponent `s^{-δ}T_s - 2τ` -/
def AssertFt : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    Q.IsCube → Q.s = s → H ≠ 0 → B9 P s H Hact → B10 P s H b → Admitted P H Q lam →
    lam.caps.Perm (capsOf rk Q G) → ext.fits Q lam → GraphOk Q G → CapBase G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (X.d * s) → (P.B : ℝ) ≤ e.r → P.K * e.r ≤ s → s ≤ 2 * P.K ^ 2 * e.r →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(s ^ (-P.δ) * TT P H s) + 2 * τ)) * Zo P (gOf Hact) b Φ ext Q lam
/-- (F4) plus `τ` -/
def AssertPt : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag),
    Q.IsCube → Q.s = s → er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → B10 P s H b → Unrestr Q lam →
    ext.fits Q lam → GraphOk Q G → (∀ i, Λ - s ^ (-P.δ) ≤ (G.edge i).charge) → FlagsOk P r₀ s Q Fl →
    upper (Zw rk P (gOf Hact) b Φ ext Q lam G H Fl fun _ => 1)
      (P.p * Q.vol + X.C₁ * n3 b ^ 2 * Q.vol + X.C₂ * s ^ (2 + P.σ) + τ)
/-- (F5) minus `τ` -/
def LowerAtt (C : ℝ) : Prop :=
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM), Q.IsCube → Q.s = s →
    er (cstar P * s ^ P.ξ₁) ≤ H → B9 P s H Hact → Adm P H Q lam → ext.fits Q lam →
    ((P.p * Q.vol - C * TT P H s - τ : ℝ) : EReal) ≤ logZ (Zo P (gOf Hact) 0 Φ ext Q lam) + (Hm Hact (netCount Q lam) : EReal)
end

section
variable {rk : RankRule} {X : Fixd} {P : Params} {Λ r₀ : ℝ} {Φ Φ' : MPot} {τ s : ℝ}
theorem assertFt_zero : AssertFt rk X P Λ r₀ Φ 0 s ↔ AssertFv rk X P Λ r₀ Φ s := by unfold AssertFt AssertFv; simp only [mul_zero, add_zero]
theorem assertPt_zero : AssertPt rk X P Λ r₀ Φ 0 s ↔ AssertP rk X P Λ r₀ Φ s := by unfold AssertPt AssertP; simp only [add_zero]
theorem lowerAtt_zero {C : ℝ} : LowerAtt P Φ 0 s C ↔ LowerAt P Φ C s := by unfold LowerAtt LowerAt; simp only [sub_zero]
/-- B.D5: "(F) for the prefix gives (F) for prefix plus tail with exponent `s^{-δ}T_s - 2τ_s`" -/
theorem F_tail (ht : TailLe Φ' Φ s τ) (h : AssertFv rk X P Λ r₀ Φ s) : AssertFt rk X P Λ r₀ Φ' τ s := by
  intro Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  refine (zw_tail ht a1 a2 rk P _ b ext lam G H Fl _).trans ?_
  refine (mul_le_mul' le_rfl (h Q H Ha b lam ext G Fl e a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17)).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (zoF_tail ht.symm a1 a2 P _ b ext lam _))).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3; ring
theorem P_tail (ht : TailLe Φ' Φ s τ) (h : AssertP rk X P Λ r₀ Φ s) : AssertPt rk X P Λ r₀ Φ' τ s :=
  fun Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    upper_tail (zw_tail ht a1 a2 rk P _ b ext lam G H Fl _) (h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
theorem L_tail {C : ℝ} (ht : TailLe Φ' Φ s τ) (h : LowerAt P Φ C s) : LowerAtt P Φ' τ s C :=
  fun Q H Ha lam ext a1 a2 a3 a4 a5 a6 => low_tail (zoF_tail ht.symm a1 a2 P _ 0 ext lam _) (h Q H Ha lam ext a1 a2 a3 a4 a5 a6)
/-- "the surface term absorbs `τ_s`": P with loss `τ ≤ κ s^{2+σ}` is P with `C₂ + κ` -/
theorem P_absorb {κ : ℝ} (hk : τ ≤ κ * s ^ (2 + P.σ)) (h : AssertPt rk X P Λ r₀ Φ τ s) : AssertP rk { X with C₂ := X.C₂ + κ } P Λ r₀ Φ s :=
  fun Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    (h Q H Ha b lam ext G Fl a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).trans (EReal.coe_le_coe_iff.2 (by dsimp only; linarith))
end

/-! ## S-prior as the induction supplies it -/
/-- `SPrior` with loss `τ s` at side `s`; F in the form `AssertFv` (graphs of B.2). `SPriorv.old` contains the old `AssertF`, which asks F for
"graphs" that no sequence of cuts produces: the conclusion `AssertFv` of `F_22v` does not give it back. -/
structure SPriort (rk : RankRule) (X : Fixd) (Df0 : ℝ) (τ : ℝ → ℝ) (c : Case) : Prop where
  same : SameP X.P₀ c.P
  std : |c.P.μ| ≤ X.Cst * c.P.ε₀ ∧ |c.P.ν - 1| ^ 2 ≤ X.Cst * c.P.ε₀ ∧ |c.P.p - X.pst| ≤ X.Cst * c.P.ε₀
  par : 1 ≤ c.Df ∧ c.Df ^ 4 ≤ c.Λ ∧ Real.exp (2 * c.Λ ^ 2) ≤ c.r₀ ∧ 0 ≤ c.P.ε₀ ∧
    c.P.ε₀ ≤ Real.exp (-(4 * c.Λ ^ 2)) ∧ c.P.ε₀ * c.Df ≤ 1
  c11 : PotOkM c.P.ε₀ c.Φ
  F : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertFt rk X c.P c.Λ c.r₀ c.Φ (τ s) s
  P : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → AssertPt rk X c.P c.Λ c.r₀ c.Φ (τ s) s
  L : ∀ s, 3 / 2 * c.Df ≤ s → s ≤ (1 - X.cgap) * c.D → LowerAtt c.P c.Φ (τ s) s X.Cadm
  d4 : ∀ s, 3 / 2 * c.Df / c.P.K ≤ s → s ≤ (1 - X.cgap) * c.D → TermAt c.P c.Φ X.C4 s
  df : Df0 ≤ c.Df
/-- sequence of Part F with this S-prior -/
structure Sqt (rk : RankRule) (X : Fixd) (Df0 : ℝ) (τ : ℝ → ℝ) (c : ℕ → Case) : Prop where
  top : Tendsto (fun n => (c n).D) atTop atTop
  pri : ∀ n, SPriort rk X Df0 τ (c n)
  rate : ∀ n, B9 (c n).P (c n).D (c n).H (c n).Hact
  pos : ∀ n, (c n).H ≠ 0
/-- the strong S-prior of FR_Stmt is a special case: a theorem for `Sqt` with losses `τ ≥ 0` is stronger than the one for `Sqv` -/
theorem SPriort.of_v {rk : RankRule} {X : Fixd} {Df0 : ℝ} {τ : ℝ → ℝ} {c : Case} (hτ : ∀ s, 0 ≤ τ s) (h : SPriorv rk X Df0 c) : SPriort rk X Df0 τ c where
  same := h.old.same
  std := h.old.std
  par := h.old.par
  c11 := h.old.c11
  F s a b := F_tail ((TailLe.refl _ _).mono (hτ s)) (h.F s a b)
  P s a b := P_tail ((TailLe.refl _ _).mono (hτ s)) (h.old.P s a b)
  L s a b := L_tail ((TailLe.refl _ _).mono (hτ s)) (h.old.L s a b)
  d4 := h.old.d4
  df := h.df
theorem Sqt.of_v {rk : RankRule} {X : Fixd} {Df0 : ℝ} {τ : ℝ → ℝ} {c : ℕ → Case} (hτ : ∀ s, 0 ≤ τ s) (h : Sqv rk X Df0 c) : Sqt rk X Df0 τ c :=
  ⟨h.old.top, fun n => SPriort.of_v hτ (h.pri n), h.old.rate, h.old.pos⟩
end FH.T
#print axioms FH.T.F_tail
#print axioms FH.T.P_absorb
#print axioms FH.T.L_tail
#print axioms FH.T.Sqt.of_v
