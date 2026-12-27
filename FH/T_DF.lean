/-
FH.T_DF: how the parts fit. The final statements of Part D (`DR.D_17g, D_19g, D_20g`, conclusions of `partD` in FH.DX_All) supply what Part F uses at
the side `D` (Lemma F.1, F.21, F.22): the local forms `Need17k, Need19k, Need20k`. FH.DR_NeedD did this for the OLD statements `D_17, D_19, D_20` and the
old S-prior. Here: the S-prior that the induction supplies (`SPriort`: assertions with corrected graphs, losses `τ`), and the side condition `Ok` along
the sequence is a named hypothesis (`DR.StdOk`: pressure, measurability, `D_f ≥ D_f⁰`, hypotheses of G.14 at tori, i.e. the standing assumption).
Differences that remain against `Need_D_17/19/20` of FH.F_Stmt2: exteriors without markers and with valid histories (`Ext.ok`), near-cube constant `≤ k₀`.
Proofs adapted from FH.DR_NeedD. No axioms, no `sorry`.
-/
import FH.DX_All
import FH.DR_NeedD
import FH.T_Tail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH FH.DR

/-- the assertions with losses as the four predicates of S-prior in Part D -/
def AFt (rk : RankRule) (X : Fixd) (τ : ℝ → ℝ) : PriorPreds where
  F S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ AssertFt rk X S.P S.Lam S.r₀ Φ (τ s) s
  P S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ AssertPt rk X S.P S.Lam S.r₀ Φ (τ s) s
  F1 S s := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ LowerAtt S.P Φ (τ s) s X.Cadm
  C11 S _ := ∃ Φ : MPot, S.Φ = (fun Y h => Φ Y h []) ∧ PotOkM S.P.ε₀ Φ

theorem st_okt {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ} {τ : ℝ → ℝ} (hX : FixOk X) (hc : Compat X dc Df0) {c : Case} (h : SPriort rk X Df0 τ c) (hsp : Supp (st c).Φ) : StateOk X.P₀ dc (st c) := by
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
      have a2 : Df0 ^ 4 ≤ c.Λ := (pow_le_pow_left₀ a1 h.df 4).trans h.par.2.1
      have a3 : (Df0 ^ 4) ^ 2 ≤ c.Λ ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
      nlinarith [a3]
    have h2 : |c.P.ν - 1| ^ 2 ≤ (1 / 400) ^ 2 := m2.trans ((mul_le_mul_of_nonneg_left h1 hCst.le).trans hc.df)
    exact le_of_sq_le_sq h2 (by norm_num)
  refine ⟨sameP_iff.1 h.same, expOk_of_fixOk hX h.same, ?_, potOk_of_M h.c11, hsp, ?_, ?_, ?_, hε⟩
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

theorem st_priort {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ} {τ : ℝ → ℝ} (hc : Compat X dc Df0) {c : Case} (h : SPriort rk X Df0 τ c) :
    SPrior_D (AFt rk X τ) dc (st c) c.D where
  sides s h1 h2 := by
    rw [hc.cg] at h2
    exact ⟨⟨c.Φ, rfl, h.F s h1 h2⟩, ⟨c.Φ, rfl, h.P s h1 h2⟩, ⟨c.Φ, rfl, h.L s h1 h2⟩, ⟨c.Φ, rfl, h.c11⟩⟩
  df := h.par.1
  lam := h.par.2.1
  r0 := h.par.2.2.1
  e0 := by have := h.par.2.2.2.2.1; simpa [st, neg_mul] using this
  e1 := h.par.2.2.2.2.2

def runOft {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ} {τ : ℝ → ℝ} (hX : FixOk X) (hc : Compat X dc Df0) {c : ℕ → Case} (h : Sqt rk X Df0 τ c)
    (hsp : ∀ n, Supp (st (c n)).Φ) (h1 : ∀ n, 1 ≤ (c n).D) : Run (AFt rk X τ) X.P₀ dc where
  S n := st (c n)
  D n := (c n).D
  ok n := st_okt hX hc (h.pri n) (hsp n)
  prior n := st_priort hc (h.pri n)
  one := h1
  top := h.top
theorem sqt_sub {rk : RankRule} {X : Fixd} {Df0 : ℝ} {τ : ℝ → ℝ} {c : ℕ → Case} (h : Sqt rk X Df0 τ c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Sqt rk X Df0 τ (c ∘ φ) := ⟨h.top.comp hφ, fun n => h.pri _, fun n => h.rate _, fun n => h.pos _⟩

/-- `Need_D_17` for marker-free valid exteriors and `k ≤ k₀` -/
def Need17k (kmax : ℝ) (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (A₅ Csep k₀ : ℝ) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  k₀ ≤ kmax → (∀ n, ExtM.plain (ext n)) → (∀ n, (toExt (ext n)).ok (Q n) (w n)) →
  (∀ n, (Q n).IsNearCube k₀ ∧ (Q n).s = (c n).D ∧ ClassA (c n).P A₅ Csep (Q n) (w n) ∧ CapsNear (Q n) (w n) ∧ (ext n).fits (Q n) (w n)) →
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) Q w l → l.Add → l.E14 (c 0).P.σ A₅ → l.tot = 0 →
  ∀ y : ℝ, Cost q ⊤ l < er y → ∀ᶠ n in atTop, lower ((c n).P.p * (Q n).vol - y * TT (c n).P ⊤ (c n).D) (Zo (c n).P 0 0 (c n).Φ (ext n) (Q n) (w n))
/-- `Need_D_19` for marker-free valid exteriors -/
def Need19k (c : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) : Prop := ∀ (ℓ : ℝ≥0∞) (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM) (l : FluxSys),
  (∀ n, ExtM.plain (ext n)) → (∀ n, (toExt (ext n)).ok (Q n) (w n)) → ℓ ≠ 0 → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) → FluxLim c Q w l → l.Add → l.E14 (c 0).P.σ 1 →
  ∀ y : ℝ, Cost q ℓ l < er y → ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)
/-- `Need_D_20` for marker-free valid exteriors -/
def Need20k (c : ℕ → Case) : Prop := Tendsto (fun n => (c n).lam) atTop (𝓝 0) → ∀ (Q : ℕ → Box) (w : ℕ → Record) (ext : ℕ → ExtM),
  (∀ n, ExtM.plain (ext n)) → (∀ n, (toExt (ext n)).ok (Q n) (w n)) →
  (∀ n, (c n).H ≠ ⊤ ∧ ¬ Screened (c n).P (c n).H (c n).D ∧ (Q n).IsCube ∧ (Q n).s = (c n).D ∧ Adm (c n).P (c n).H (Q n) (w n) ∧
    (ext n).fits (Q n) (w n)) →
  ∀ y > 0, ∀ᶠ n in atTop, (((c n).P.p * (Q n).vol - y * (c n).T : ℝ) : EReal) ≤
    logZ (Zo (c n).P (c n).g 0 (c n).Φ (ext n) (Q n) (w n)) + (Hm (c n).Hact (netCount (Q n) (w n)) : EReal)

section main
variable {rk : RankRule} {X : Fixd} {dc : DConst} {Df0 : ℝ} {τ : ℝ → ℝ} {Ok : State → ℝ → Prop}
  (hX : FixOk X) (hc : Compat X dc Df0) {c : ℕ → Case} (h : Sqt rk X Df0 τ c) (hOk : ∀ n, Ok (st (c n)) (c n).D) (hsp : ∀ n, Supp (st (c n)).Φ)
include hX hc h hOk hsp

theorem need17t_of_D (h17 : DR.D_17g (AFt rk X τ) X.P₀ dc Ok) {qj q} (hq : DensC dc.str c qj q) : Need17k dc.k₀ c q := by
  intro A₅ Csep k₀ Q w ext l hk hpl hok hQ hfl hadd h14 htot y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  have hexp : ∀ n, ExpOk (c n).P := fun n => expOk_of_fixOk hX (h.pri n).same
  let R := runOft hX hc (sqt_sub h hsh) (fun n => hsp _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hadd' : Additive l := add_iff.1 hadd
  have amp_eq : ∀ n, amp (c (n + n0)).P ⊤ (c (n + n0)).D = (c (n + n0)).D ^ (-(c (n + n0)).P.γ) := fun n =>
    amp_top' (hexp _).p1pos (by linarith [(hexp (n + n0)).θpos, (hexp (n + n0)).θγ]) (by linarith [hn0 (n + n0) (by omega)])
  have key := h17 R (fun n => hOk _) qj q (hq.sub hsh) (fun n => Q (n + n0)) (fun n => w (n + n0)) (fun n => toExt (ext (n + n0))) A₅ Csep l ?_ ?_ ?_ htot y ?_
  · refine ev_shift n0 ?_
    filter_upwards [key] with n hn
    rw [zo_eq _ _ _ _ _ _ (hpl _)]
    have e : TT (c (n + n0)).P ⊤ (c (n + n0)).D = TR (R.S n).P (R.D n) := by
      unfold TT TR aR; rw [amp_eq]; rfl
    rw [e]; exact hn
  · intro n
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := hQ (n + n0)
    exact ⟨b1, ⟨a1, a2.trans hk, a3.trans hk, a4.trans hk⟩, hok _⟩
  · exact fun n => ⟨(hQ (n + n0)).2.2.1, (hQ (n + n0)).2.2.2.1⟩
  · intro T hT
    have := (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh
    refine this.congr fun n => ?_
    simp only [Function.comp, Case.a, amp_eq]; rfl
  · rw [e155 q hadd' htot, ← cost_eq q ⊤ hadd']; exact hy

theorem need19t_of_D (h19 : DR.D_19g (AFt rk X τ) X.P₀ dc Ok) {qj q} (hq : DensC dc.str c qj q) : Need19k c q := by
  intro ℓ Q w ext l hpl hok hℓ hlam hQ hfl hadd h14 y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOft hX hc (sqt_sub h hsh) (fun n => hsp _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h19 R (fun n => hOk _) qj q (hq.sub hsh) (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) ℓ (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) l (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (pos_iff_ne_zero.2 hℓ) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, hok _⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1⟩)
    (fun T hT => (hfl T.f T.j T.k1 T.k2 hT.1 hT.2).comp hsh)
  refine ev_shift n0 ?_
  filter_upwards [key y (by rw [← cost_eq q ℓ (add_iff.1 hadd)]; exact hy)] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn

theorem need20t_of_D (h20 : DR.D_20g (AFt rk X τ) X.P₀ dc Ok) : Need20k c := by
  intro hlam Q w ext hpl hok hQ y hy
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hsh := tendsto_add_atTop_nat n0
  let R := runOft hX hc (sqt_sub h hsh) (fun n => hsp _) (fun n => hn0 (n + n0) (Nat.le_add_left _ _))
  have hfin : ∀ n, (c n).Hact ≠ ⊤ := fun n => ((h.rate n).2.trans_lt (lt_top_iff_ne_top.2 (hQ n).1)).ne
  have key := h20 R (fun n => hOk _) (fun n => (c (n + n0)).H) (fun n => (c (n + n0)).Hact) (fun n => Q (n + n0)) (fun n => w (n + n0))
    (fun n => toExt (ext (n + n0))) (fun n => ⟨(hQ _).1, h.pos _, Or.inl ⟨(hQ _).1, h.rate _⟩⟩) (hlam.comp hsh)
    (fun n => ⟨(hQ _).2.2.2.1, (hQ _).2.2.1, hok _⟩) (fun n => ⟨(hQ _).2.1, (hQ _).2.2.2.2.1⟩) y hy
  refine ev_shift n0 ?_
  filter_upwards [key] with n hn
  rw [zo_eq _ _ _ _ _ _ (hpl _)]
  exact move_pin (hfin _) hn
end main

/-- **`partD` supplies Part F**: from the assumptions left in FH.DX_All, for one `k₀`, one `D_f⁰` -/
theorem partD_supplies {rk : RankRule} {X : Fixd} {τ : ℝ → ℝ} {G14 : State → ℕ → Prop} {dc : DConst} {Pal : Palette} (hX : FixOk X)
    (h14 : Asm14 (AFt rk X τ) G14 X.P₀ dc Pal) (h17 : Asm17 (AFt rk X τ) G14 X.P₀ dc Pal) (h19 : Asm19 X.P₀ dc) (h20 : Asm20 (AFt rk X τ) G14 X.P₀ dc Pal) :
    ∃ k, KOk X.P₀ dc k ∧ ∃ Df0, ∀ Df1, Compat X (dc.kk k) Df1 → ∀ c, Sqt rk X Df1 τ c → (∀ n, Supp (st (c n)).Φ) → (∀ n, OkAt G14 dc k Df0 (st (c n)) (c n).D) →
      Need20k c ∧ ∀ qj q, DensC (dc.kk k).str c qj q → Need17k (dc.kk k).k₀ c q ∧ Need19k c q := by
  obtain ⟨k, hk, Df0, -, h1, h2⟩ := partD h14
  obtain ⟨-, a, b⟩ := h1 h17
  exact ⟨k, hk, Df0, fun Df1 hc c hs hsp hOk => ⟨need20t_of_D hX hc hs hOk hsp (h2 h20), fun qj q hq =>
    ⟨need17t_of_D hX hc hs hOk hsp a hq, need19t_of_D hX hc hs hOk hsp (b h19) hq⟩⟩⟩
end FH.T
#print axioms FH.T.partD_supplies
