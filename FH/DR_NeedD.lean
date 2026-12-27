/-
FH.DR_NeedD: second reading of Part D: Part F's assumption `Need_D` against Part D's `D_17`, `D_19`, `D_20`.
Result: for every sequence of Part F with `D_f ≥ Df0`, the three statements of Part D give the three local statements `Need_D_17`, `Need_D_19`,
`Need_D_20` for MARKER-FREE exteriors and near-cube constants `k ≤ k₀`, with the real assertions F, P, F.1, C.11 as S-prior (`AF`).
`Need_D` itself says more. What this derivation does not give (no counterexample is claimed):
 (a) existence of `q` on a subsequence, with (E1) for constants independent of the sequence (Definition of the density and D.16(i): hypothesis `hdens`);
 (b) no lower bound on `D_f`, whereas (D1) needs `|ν-1| ≤ 1/400` (v19 has `D_f ≥ D_f⁰`);
 (c) exteriors that carry markers (a potential with fixed markers is not `PotOk`: periods), and all `k₀`.
No axioms, no `sorry`.
-/
import FH.DR_Equiv
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH

/-! ## E.15(5) for additive systems -/

/-- **E.15(5)**, `min = 𝒞_∞(ℓ)` for `ℓ(1) = 0`: proved for additive families. -/
theorem e155 (q : V3_D → ℝ) {l : Tile → ℝ} (hl : Additive l) : E_15_5 q l := by
  classical
  intro h0
  apply le_antisymm
  · unfold Clam
    refine le_iInf fun J => le_iInf fun np => le_iInf fun nm => le_iInf fun hf => ?_
    rw [if_pos rfl, add_zero]
    have ht := feasible_tot hl hf.1
    have i1 := hf.1.2.1
    have i2 := hf.1.2.2.1
    have zero : ∀ m : Measure V3_D, IsFiniteMeasure m → (m Set.univ).toReal = 0 → m = 0 := fun m hm h =>
      Measure.measure_univ_eq_zero.1 (((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (measure_ne_top _ _))
    have hz : np = 0 ∧ nm = 0 := by
      rw [h0] at ht
      rcases (hf.2 rfl).2.2 h0 with h | h
      · subst h; exact ⟨rfl, zero _ i2 (by simpa using ht)⟩
      · subst h; exact ⟨zero _ i1 (by simpa using ht), rfl⟩
    refine iInf₂_le_of_le J ⟨hf.1.1, fun f hfs => ?_⟩ le_rfl
    have := hf.1.2.2.2.2.2 f hfs
    rw [hz.1, hz.2] at this; simpa using this
  · unfold Cmin
    refine le_iInf fun J => le_iInf fun hJ => ?_
    unfold Clam
    refine iInf₂_le_of_le J 0 (iInf₂_le_of_le 0 ⟨⟨hJ.1, inferInstance, inferInstance, by simp, by simp, fun f hf => by simpa using hJ.2 f hf⟩,
      fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩ ?_)
    rw [if_pos rfl, add_zero]

/-! ## Constants and states -/

/-- the real assertions of Part F as the four predicates of `SPrior_D` -/
def AF (rk : RankRule) (X : Fixd) : PriorPreds where
  F S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ AssertF rk X S.P S.Lam S.r₀ Φ s
  P S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ AssertP rk X S.P S.Lam S.r₀ Φ s
  F1 S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ LowerAt S.P Φ X.Cadm s
  C11 S _ := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ PotOkM S.P.ε₀ Φ

/-- the constants of Part D fit those of Part F -/
structure Compat (X : Fixd) (dc : DConst) (Df0 : ℝ) : Prop where
  cg : dc.cgap = X.cgap
  cμ : X.Cst ≤ dc.cμ
  mp : X.pst + X.Cst ≤ dc.Mp
  d1 : D1 { X.P₀ with ν := 1 } dc
  one : 1 ≤ Df0
  df : X.Cst * Real.exp (-(4 * Df0 ^ 8)) ≤ (1 / 400) ^ 2

/-- a threshold for `D_f` with the last property exists -/
theorem df0_exists (Cs : ℝ) : ∃ Df0 : ℝ, 1 ≤ Df0 ∧ Cs * Real.exp (-(4 * Df0 ^ 8)) ≤ (1 / 400) ^ 2 := by
  have h : Tendsto (fun x : ℝ => Cs * Real.exp (-(4 * x ^ 8))) atTop (𝓝 (Cs * 0)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)))).const_mul _
  rw [mul_zero] at h
  obtain ⟨x, h1, h2⟩ := ((eventually_ge_atTop 1).and (h.eventually_le_const (by norm_num : (0 : ℝ) < (1 / 400) ^ 2))).exists
  exact ⟨x, h1, h2⟩

/-- the exponent list of Part D follows from (F2) -/
theorem expOk_of_fixOk {X : Fixd} (h : FixOk X) {P : Params} (hs : SameP X.P₀ P) : ExpOk P := by
  obtain ⟨-, e2, e3, e4, e5, e6, -⟩ := hs
  have hξ : P.ξ₁ = X.P₀.ξ₁ := by unfold Params.ξ₁; rw [e5, e6]
  obtain ⟨a, b, c, d, e, f, -⟩ := h.g11
  constructor <;> (try rw [hξ]) <;> (try rw [e2]) <;> (try rw [e3]) <;> (try rw [e4]) <;> (try rw [e5]) <;> (try rw [e6]) <;>
    linarith [h.g2, h.g3, h.g4, h.g12.1, h.g12.2.1, h.g12.2.2]

variable {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ}

def st (c : Case) : State := ⟨c.P, fun Y h => c.Φ Y h [], c.Df, c.Λ, c.r₀⟩

theorem potOk_of_M {P : Params} {Φ : MPot} (h : PotOkM P.ε₀ Φ) : PotOk P (fun Y s => Φ Y s []) where
  reads Y s s' hs := h.reads Y s s' [] [] hs rfl
  norm := by obtain ⟨β, h1, h2⟩ := h.norm; exact ⟨β, fun Y s => h1 Y s [], h2⟩
  small := h.small
  periods a j Y s h1 h2 := by simpa using h.periods a j Y s [] h1 h2
  rev Y s hs := by simpa using h.rev Y s [] hs
  nopin Y s hs := h.nopin Y s [] hs

theorem st_ok (hX : FixOk X) (hc : Compat X dc Df0) {c : Case} (h : SPrior rk X c) (hdf : Df0 ≤ c.Df ∧ Supp (st c).Φ) : StateOk X.P₀ dc (st c) := by
  have hε : 0 ≤ c.P.ε₀ := h.par.2.2.2.1
  have hsm := h.c11.small
  have hCst : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
  obtain ⟨m1, m2, m3⟩ := h.std
  have hd := hc.d1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h.same
  have hν : |c.P.ν - 1| ≤ 1 / 400 := by
    have h1 : c.P.ε₀ ≤ Real.exp (-(4 * Df0 ^ 8)) := by
      refine h.par.2.2.2.2.1.trans (Real.exp_le_exp.2 ?_)
      have a1 : 0 ≤ Df0 := by linarith [hc.one]
      have a2 : Df0 ^ 4 ≤ c.Λ := (pow_le_pow_left₀ a1 hdf.1 4).trans h.par.2.1
      have a3 : (Df0 ^ 4) ^ 2 ≤ c.Λ ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
      nlinarith [a3]
    have h2 : |c.P.ν - 1| ^ 2 ≤ (1 / 400) ^ 2 := m2.trans ((mul_le_mul_of_nonneg_left h1 hCst.le).trans hc.df)
    exact le_of_sq_le_sq h2 (by norm_num)
  refine ⟨sameP_iff.1 h.same, expOk_of_fixOk hX h.same, ?_, potOk_of_M h.c11, hdf.2, ?_, ?_, ?_, hε⟩
  · have b1 := hd.h0pos; have b2 := hd.C0pos; have b3 := hd.h0le; have b4 := hd.hh; have b5 := hd.hB; have b6 := hd.cB
    have b7 := hd.BcP; have b8 := hd.Bdy; have b9 := hd.k0
    simp only at b1 b2 b3 b4 b5 b6 b7 b8 b9
    rw [← e7] at b1 b3 b4 b6
    rw [← e8] at b2
    rw [← e9] at b5 b6 b7 b8 b9
    exact ⟨b1, b2, hd.hspos, hd.Cra1, hd.Cgen6, b3, hν, b4, b5, b6, b7, hd.cPb, b8, b9, hd.gap, hd.sep⟩
  · exact m1.trans (mul_le_mul_of_nonneg_right hc.cμ hε)
  · exact m2.trans (mul_le_mul_of_nonneg_right hc.cμ hε)
  · have hp := hX.pos.2.2.2.2.2.2.2.2
    have h3 : X.Cst * c.P.ε₀ ≤ X.Cst := mul_le_of_le_one_right hCst.le hsm
    have h4 : |c.P.p| ≤ |c.P.p - X.pst| + |X.pst| := by
      have := abs_add_le (c.P.p - X.pst) X.pst; simpa using this
    rw [abs_of_pos hp] at h4
    exact h4.trans (by linarith [hc.mp])

theorem st_prior (hc : Compat X dc Df0) {c : Case} (h : SPrior rk X c) : SPrior_D (AF rk X) dc (st c) c.D where
  sides s h1 h2 := by
    rw [hc.cg] at h2
    exact ⟨⟨c.Φ, rfl, h.F s h1 h2⟩, ⟨c.Φ, rfl, h.P s h1 h2⟩, ⟨c.Φ, rfl, h.L s h1 h2⟩, ⟨c.Φ, rfl, h.c11⟩⟩
  df := h.par.1
  lam := h.par.2.1
  r0 := h.par.2.2.1
  e0 := by have := h.par.2.2.2.2.1; simpa [st, neg_mul] using this
  e1 := h.par.2.2.2.2.2

/-- a sequence of Part F as a `Run` of Part D -/
def runOf (hX : FixOk X) (hc : Compat X dc Df0) {c : ℕ → Case} (h : Sq rk X c) (hdf : ∀ n, Df0 ≤ (c n).Df ∧ Supp (st (c n)).Φ) (h1 : ∀ n, 1 ≤ (c n).D) :
    Run (AF rk X) X.P₀ dc where
  S n := st (c n)
  D n := (c n).D
  ok n := st_ok hX hc (h.pri n) (hdf n)
  prior n := st_prior hc (h.pri n)
  one := h1
  top := h.top

/-- the density of Part D for a sequence of Part F (`Density`, written without a `Run`) -/
def DensC (str : ℝ) (c : ℕ → Case) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ) : Prop :=
  (∃ j₀, ∀ j ≥ j₀, ∀ z, ∀ ε > 0, ∀ᶠ n in atTop, let P := (c n).P; let Q := Qj (c n).D j; let a := aR P (c n).D
    ((P.p * Q.vol + a ^ 2 * Q.vol * (qj j z - ε) : ℝ) : EReal) ≤ openSup (st (c n)) str Q (a • z) ∧
      openSup (st (c n)) str Q (a • z) ≤ ((P.p * Q.vol + a ^ 2 * Q.vol * (qj j z + ε) : ℝ) : EReal)) ∧ ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (q z))

theorem DensC.sub {str : ℝ} {c : ℕ → Case} {qj q} (h : DensC str c qj q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : DensC str (c ∘ φ) qj q := by
  obtain ⟨⟨j₀, h1⟩, h2⟩ := h
  exact ⟨⟨j₀, fun j hj z ε hε => hφ.eventually (h1 j hj z ε hε)⟩, h2⟩

theorem Sq.sub' {c : ℕ → Case} (h : Sq rk X c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Sq rk X (c ∘ φ) :=
  ⟨h.top.comp hφ, fun n => h.pri _, fun n => h.rate _, fun n => h.pos _⟩

theorem ev_shift {p : ℕ → Prop} (n0 : ℕ) (h : ∀ᶠ n in atTop, p (n + n0)) : ∀ᶠ n in atTop, p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨N + n0, fun n hn => ?_⟩
  have := hN (n - n0) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-! ## Kernels and exteriors -/

/-- marker-free exteriors -/
def ExtM.plain : ExtM → Prop | .open_ => True | .cond _ m => m = []
def toExt : ExtM → Ext | .open_ => .open_ | .cond h _ => .cond h
theorem toExt_fits {Q : Box} {w : Record} {e : ExtM} (h : e.fits Q w) : (toExt e).fits Q w := by cases e <;> exact h
theorem zo_eq (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (Q : Box) (w : Record) {e : ExtM} (h : ExtM.plain e) :
    Zo P g b Φ e Q w = Zcirc P g b (PhiOn (fun Y s => Φ Y s []) Q (toExt e)) Q w := by
  have hΦ : PhiOnM Φ Q e [] = PhiOn (fun Y s => Φ Y s []) Q (toExt e) := by
    cases e with
    | open_ => rfl
    | cond h₀ m => change m = [] at h; subst h; rfl
  unfold Zo ZoF Zcirc kernelF kernel
  simp only [mul_one, hΦ]

theorem amp_top' {P : Params} (hp : 0 < P.p₁) (hγ : 0 ≤ P.γ) {s : ℝ} (hs : 0 < s) : amp P ⊤ s = s ^ (-P.γ) := by
  unfold amp
  rw [ENNReal.top_rpow_of_neg (by linarith)]
  simp only [ENNReal.toReal_zero]
  exact max_eq_left ((min_le_right _ _).trans (Real.rpow_nonneg hs.le _))

/-! ## The local statements -/

/-- `Need_D_17` for marker-free exteriors and `k ≤ k₀` -/
def Need17m (kmax : ℝ) (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (A₅ Csep k₀ : ℝ) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  k₀ ≤ kmax → (∀ n, ExtM.plain (ext n)) →
  (∀ n, (Q n).IsNearCube k₀ ∧ (Q n).s = (c n).D ∧ ClassA (c n).P A₅ Csep (Q n) (w n) ∧ CapsNear (Q n) (w n) ∧ (ext n).fits (Q n) (w n)) →
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) Q w l → l.Add → l.E14 (c 0).P.σ A₅ → l.tot = 0 →
  ∀ y : ℝ, Cost q ⊤ l < er y → ∀ᶠ n in atTop, lower ((c n).P.p * (Q n).vol - y * TT (c n).P ⊤ (c n).D) (Zo (c n).P 0 0 (c n).Φ (ext n) (Q n) (w n))
/-- `Need_D_19` for marker-free exteriors -/
def Need19m (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (ℓ : ℝ≥0∞) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  (∀ n, ExtM.plain (ext n)) → ℓ ≠ 0 → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) → FluxLim c Q w l → l.Add → l.E14 (c 0).P.σ 1 →
  ∀ y : ℝ, Cost q ℓ l < er y → ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- `Need_D_20` for marker-free exteriors -/
def Need20m (c : ℕ → Case) : Prop := Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM),
  (∀ n, ExtM.plain (ext n)) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) →
  ∀ y > 0, ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)

/-- the pin term may stand on either side when `H_act < ∞` -/
theorem move_pin {x : ℝ} {Ha : ℝ≥0∞} (hHa : Ha ≠ ⊤) {Q : Box} {w : Record} {Z : ℝ≥0∞} (h : lower (x - Ha.toReal * mAbs Q w) Z) :
    (x : EReal) ≤ logZ Z + (Hm Ha (netCount Q w) : EReal) := by
  have hm : (Hm Ha (netCount Q w) : EReal) = ((Ha.toReal * mAbs Q w : ℝ) : EReal) := by
    unfold Hm mAbs
    have hne : Ha * ((netCount Q w).natAbs : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hHa (ENNReal.natCast_ne_top _)
    rw [← EReal.coe_ennreal_toReal hne, ENNReal.toReal_mul]
    simp [Nat.cast_natAbs]
  rw [hm]
  have h2 := add_le_add_right h ((Ha.toReal * mAbs Q w : ℝ) : EReal)
  rw [← EReal.coe_add] at h2
  simpa using h2

section main
variable (hX : FixOk X) (hc : Compat X dc Df0) {c : ℕ → Case} (h : Sq rk X c) (hdf : ∀ n, Df0 ≤ (c n).Df ∧ Supp (st (c n)).Φ)
include hX hc h hdf

theorem need17_of_D (h17 : D_17 (AF rk X) X.P₀ dc) {qj q} (hq : DensC dc.str c qj q) : Need17m dc.k₀ c q := by
  intro A₅ Csep k₀ Q w ext l hk hpl hQ hfl hadd h14 htot y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  have hexp : ∀ n, ExpOk (c n).P := fun n => expOk_of_fixOk hX (h.pri n).same
  let R := runOf hX hc (Sq.sub' h hsh) (fun n => hdf _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hadd' : Additive l := add_iff.1 hadd
  have amp_eq : ∀ n, amp (c (n + n0)).P ⊤ (c (n + n0)).D = (c (n + n0)).D ^ (-(c (n + n0)).P.γ) := fun n =>
    amp_top' (hexp _).p1pos (by linarith [(hexp (n + n0)).θpos, (hexp (n + n0)).θγ]) (by linarith [hn0 (n + n0) (by omega)])
  have key := h17 R qj q (hq.sub hsh) (fun n => Q (n + n0)) (fun n => w (n + n0)) (fun n => toExt (ext (n + n0))) A₅ Csep l ?_ ?_ ?_ htot y ?_
  · refine ev_shift n0 ?_
    filter_upwards [key] with n hn
    rw [zo_eq _ _ _ _ _ _ (hpl _)]
    have e : TT (c (n + n0)).P ⊤ (c (n + n0)).D = TR (R.S n).P (R.D n) := by
      unfold TT TR aR; rw [amp_eq]; rfl
    rw [e]; exact hn
  · intro n
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hQ (n + n0)
    exact ⟨b1, ⟨a1, a2.trans hk, a3.trans hk, a4.trans hk⟩, toExt_fits b4⟩
  · exact fun n => (hQ (n + n0)).2.2.1
  · intro T hT
    have := (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh
    refine this.congr fun n => ?_
    simp only [Function.comp, Case.a, amp_eq]; rfl
  · rw [e155 q hadd' htot, ← cost_eq q ⊤ hadd']; exact hy

theorem need19_of_D (h19 : D_19 (AF rk X) X.P₀ dc) {qj q} (hq : DensC dc.str c qj q) : Need19m c q := by
  intro ℓ Q w ext l hpl hℓ hlam hQ hfl hadd h14 y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOf hX hc (Sq.sub' h hsh) (fun n => hdf _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h19 R qj q (hq.sub hsh) (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) ℓ (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) l (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (pos_iff_ne_zero.2 hℓ) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, toExt_fits (hQ _).2.2.2.2.2⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1.1⟩)
    (fun T hT => (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh)
  refine ev_shift n0 ?_
  filter_upwards [key.2 y (by rw [← cost_eq q ℓ (add_iff.1 hadd)]; exact hy)] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn

theorem need20_of_D (h20 : D_20 (AF rk X) X.P₀ dc) : Need20m c := by
  intro hlam Q w ext hpl hQ y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOf hX hc (Sq.sub' h hsh) (fun n => hdf _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h20 R (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, toExt_fits (hQ _).2.2.2.2.2⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1.1⟩) y hy
  refine ev_shift n0 ?_
  filter_upwards [key] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn
end main

/-- `Need_D` with the three repairs: threshold for `D_f`, marker-free exteriors, `k ≤ kmax`. -/
def NeedDv (rk : RankRule) (X : Fixd) (Df0 kmax cq Cq : ℝ) : Prop := ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → (∀ n, Df0 ≤ (c n).Df ∧ Supp (st (c n)).Φ) →
  ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧ ∀ s' : ℕ → ℕ, StrictMono s' →
    Need17m kmax (c ∘ s ∘ s') q ∧ Need19m (c ∘ s ∘ s') q ∧ Need20m (c ∘ s ∘ s')

/-- **Part F's assumption from Part D**, in the repaired form. `hdens`: the Definition of the density with Lemma D.16(i). -/
theorem needDv_of_D {cq Cq : ℝ} (hX : FixOk X) (hc : Compat X dc Df0)
    (h17 : ∀ A > 0, D_17 (AF rk { X with Cadm := A }) X.P₀ dc) (h19 : ∀ A > 0, D_19 (AF rk { X with Cadm := A }) X.P₀ dc)
    (h20 : ∀ A > 0, D_20 (AF rk { X with Cadm := A }) X.P₀ dc)
    (hdens : ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → (∀ n, Df0 ≤ (c n).Df ∧ Supp (st (c n)).Φ) → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ qj q, QOk q cq Cq ∧
      DensC dc.str (c ∘ s) qj q) : NeedDv rk X Df0 dc.k₀ cq Cq := by
  intro A hA c h hdf
  obtain ⟨s, hs, qj, q, hq, hd⟩ := hdens A hA c h hdf
  have hX' := fixOk_adm hX hA
  have hc' : Compat { X with Cadm := A } dc Df0 := ⟨hc.cg, hc.cμ, hc.mp, hc.d1, hc.one, hc.df⟩
  refine ⟨s, hs, q, hq, fun s' hs' => ?_⟩
  have h' := Sq.sub' (Sq.sub' h hs.tendsto_atTop) hs'.tendsto_atTop
  have hd' := hd.sub hs'.tendsto_atTop
  exact ⟨need17_of_D hX' hc' h' (fun n => hdf _) (h17 A hA) hd', need19_of_D hX' hc' h' (fun n => hdf _) (h19 A hA) hd',
    need20_of_D hX' hc' h' (fun n => hdf _) (h20 A hA)⟩
#print axioms e155
#print axioms needDv_of_D
end FH.DR
