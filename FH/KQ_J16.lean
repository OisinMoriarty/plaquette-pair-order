/-
FH.KQ_J16: **Lemma D.16(i)**. `j16_of`: `J16 A P₀ c Ok c_per (max C₁ C_bare)` from the numbered inputs of the text: Theorem C.11 ((A1) for the potential; (C21) for the change of prefix), P at the prior sides (F4), (F8), (GP).
`d16_i`: with `FH.K.d16_of` the whole of D.16(i) with the paragraph "Which upper constant". `p4_AFu`: the predicate `A.P` used in Parts D-J gives `P4`.
Side condition of the encoding: the strip `str` of the walls satisfies `0 ≤ str ≤ 16` (`str` is free in `PartK`; the text: "outer strip of fixed width", 16 in (F4)). No axioms, no `sorry`.
-/
import FH.KQ_Low
import FH.KQ_Up
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.T.U
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {P₀ : Params} {c : DConst}
/-- a run without its first members -/
def drop (R : Run A P₀ c) (N : ℕ) : Run A P₀ c :=
  ⟨fun n => R.S (n + N), fun n => R.D (n + N), fun n => R.ok _, fun n => R.prior _, fun n => R.one _, R.top.comp (tendsto_add_atTop_nat N)⟩
/-- hypotheses that hold only for `D ≥ D₀` are enough -/
theorem j16_tail {Ok : State → ℝ → Prop} {cper Cq D₀ : ℝ} (h : K.J16 A P₀ c (fun S D => Ok S D ∧ D₀ ≤ D) cper Cq) : K.J16 A P₀ c Ok cper Cq := by
  intro R hOk qj q hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (R.top.eventually_ge_atTop D₀)
  refine h (drop R N) (fun n => ⟨hOk _, hN _ (Nat.le_add_left _ _)⟩) qj q ⟨?_, hq.2⟩
  obtain ⟨j₀, H⟩ := hq.1
  exact ⟨j₀, fun j hj z ε hε => (tendsto_add_atTop_nat N).eventually (H j hj z ε hε)⟩
/-- **the inputs of the proof of D.16(i)** -/
structure In16 (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (G14 : State → ℕ → Prop) (Ψ : State → ℕ → MPot) (cper C₁ C₂ Cb : ℝ) : Prop where
  /-- Theorem C.11, (A1): the potential is a prefix read without markers -/
  pot : ∀ S D, StateOk P₀ c S → Ok S D → ∃ Φ, Sup S Φ
  /-- C.0: measurable in the times -/
  meas : ∀ S D, Ok S D → DR.MeasOk S.Φ
  /-- standing assumption , l. 3095: the hypotheses of Theorem G.14 at the tori used -/
  g14 : ∀ S D, StateOk P₀ c S → Ok S D → Tori G14 c S D
  /-- (F4) -/
  p4 : P4 A P₀ c Ok C₁ C₂
  /-- (F8) -/
  f8 : F8c P₀ c Ok Cb
  /-- (GP). `G14` must contain that `S.P.p` is the pressure (`DR.PresOk`): the conclusion contains `p`, which `FH.T.U.G14u` alone leaves free -/
  gp : GPlow P₀ c G14 Ψ cper
  /-- Theorem C.11(d), (C21) -/
  pfx : Pfx P₀ c Ok Ψ
/-- **D.16(i), all of `J16`** -/
theorem j16_of {Ok : State → ℝ → Prop} {G14 : State → ℕ → Prop} {Ψ : State → ℕ → MPot} {cper C₁ C₂ Cb : ℝ} (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hc : 0 ≤ cper) (I : In16 A P₀ c Ok G14 Ψ cper C₁ C₂ Cb) :
    K.J16 A P₀ c Ok cper (max C₁ Cb) := by
  intro R hOk qj q hq
  obtain ⟨j₀, H⟩ := hq.1
  refine ⟨max j₀ 1, fun j hj z => ?_⟩
  have h1 : j₀ ≤ j := le_of_max_le_left hj
  have up : ∀ z, qj j z ≤ max C₁ Cb * V3_D.sq z := fun z => up_j h0 h16 I.pot I.p4 I.f8 R hOk (H j h1 z)
  refine ⟨low_j hc h0 I.pot I.meas I.g14 I.gp I.pfx R hOk (le_of_max_le_right hj) (H j h1 z) (H j h1 0) ?_, up z, mono_j R h0 (fun n => I.pot _ _ (R.ok n) (hOk n)) (H j h1 z) (H (j + 1) (by omega) z)⟩
  have := up 0
  rwa [show V3_D.sq (0 : V3_D) = 0 by simp [V3_D.sq], mul_zero] at this
theorem d16_i {Ok : State → ℝ → Prop} {G14 : State → ℕ → Prop} {Ψ : State → ℕ → MPot} {cper C₁ C₂ Cb : ℝ} (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hc : 0 < cper) (I : In16 A P₀ c Ok G14 Ψ cper C₁ C₂ Cb) :
    D_16_ig A P₀ c Ok cper (max C₁ Cb) (max C₁ Cb) := K.d16_of I.meas hc (j16_of h0 h16 hc.le I)
/-! ## `A.P` of Parts D-J -/
theorem gOf_t : gOf ⊤ = 0 := by simp [gOf]
/-- no graph, no flags -/
theorem zw_free (rk : RankRule) (P : Params) (b : Fin 3 → ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) {lam : Record} (h : Unrestr Q lam) :
    Zw rk P 0 b Φ ext Q lam Graph.empty ⊤ [] (fun _ => 1) = Zo P 0 b Φ ext Q lam := by
  classical
  have e1 : nSrc Q Graph.empty = 0 := by unfold nSrc; rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => v.elim0
  have e2 : ∀ D f, edgeX Q D Graph.empty f = 0 := fun D f => Finset.sum_eq_zero fun e _ => e.elim0
  have e4 : (Graph.empty).marks = [] := by simp [Graph.marks, Graph.empty]
  have e5 : (∑ e : Fin Graph.empty.E, if Full Q Graph.empty e then (Graph.empty.edge e).charge else 0) = 0 := Finset.sum_eq_zero fun e _ => e.elim0
  have e6 : presG Q lam Graph.empty = lam.timed := by
    have : lam.acts.filter (fun a => a.kind ≠ .cap) = lam.acts := by
      apply List.filter_eq_self.2; intro a ha; rw [(h a ha).1]; rfl
    unfold presG; rw [this]; simp [Record.timed, Graph.empty]
  unfold Zw ZG Zo ZoF
  rw [e1, e2, e4, e5, e6]
  simp
theorem p4_AFu {rk : RankRule} {X : Fixd} {Cp : ℝ} {Ok : State → ℝ → Prop} : P4 (AFu rk X Cp) P₀ c Ok X.C₁ (|X.C₂| + 129 ^ 2 * |Cp| + 1) := by
  intro S D hS _ s hs1 hA Q lam b hQ hQs hl hb
  obtain ⟨Φ, p0, hΦ, hp, -, hA⟩ := hA
  have s0 : 0 < s := by linarith
  have hσ := hS.exp.σpos
  have B9t : B9 { S.P with p := p0 } s ⊤ ⊤ := ⟨le_top, le_rfl⟩
  have B10t : B10 { S.P with p := p0 } s ⊤ b := by
    unfold B10
    rw [show amp { S.P with p := p0 } ⊤ s = s ^ (-S.P.γ) from DR.amp_top' (P := { S.P with p := p0 }) hS.exp.p1pos (hS.exp.θpos.trans hS.exp.θγ).le s0]
    exact hb
  have k := hA Q ⊤ ⊤ b lam .open_ Graph.empty [] hQ hQs le_top B9t B10t hl trivial ⟨graphOk_empty Q, fun v => v.elim0, fun v => v.elim0, fun i => i.elim0⟩ (fun i => i.elim0) ⟨by simp, by simp, by simp, by simp, by simp⟩
  rw [gOf_t, zw_free rk _ b Φ .open_ Q hl] at k
  have e : Zfree S b .open_ Q lam = Zo { S.P with p := p0 } 0 b Φ .open_ Q lam := by
    unfold Zfree Zcirc kernel Zo ZoF kernelF; rw [hΦ]; simp only [mul_one]; rfl
  rw [e]
  refine (FH.K.up_iff.1 k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have L1 : (Q.L1 : ℝ) ≤ 129 * s := by have := (abs_le.1 hQ.2.2.1).2; rw [hQs] at this; norm_num [b₀] at this; linarith
  have L0 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have v : Q.vol ≤ 129 ^ 2 * s ^ 2 * s := by
    unfold Box.vol; rw [← hQ.2.1, hQ.2.2.2, hQs]
    exact mul_le_mul_of_nonneg_right (by nlinarith) s0.le
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have w1 : 1 ≤ s ^ (2 + S.P.σ) := Real.one_le_rpow hs1 (by linarith)
  have w2 : s ^ 2 ≤ s ^ (2 + S.P.σ) := by rw [← Real.rpow_natCast s 2]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
  have a1 : p0 * Q.vol ≤ S.P.p * Q.vol + 129 ^ 2 * |Cp| * s ^ (2 + S.P.σ) := by
    have h1 : (p0 - S.P.p) * Q.vol ≤ |Cp| / s * (129 ^ 2 * s ^ 2 * s) := mul_le_mul (by linarith [(abs_le.1 hp).1]) v v0 (by positivity)
    have h2 : |Cp| / s * (129 ^ 2 * s ^ 2 * s) = 129 ^ 2 * |Cp| * s ^ 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left w2 (show 0 ≤ 129 ^ 2 * |Cp| by positivity)
    linarith
  have a2 : X.C₂ * s ^ (2 + S.P.σ) ≤ |X.C₂| * s ^ (2 + S.P.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have a3 : FH.U.τc s ≤ 1 := by unfold FH.U.τc; norm_num
  dsimp only
  linarith
end FH.KQ
#print axioms FH.KQ.d16_i
#print axioms FH.KQ.p4_AFu
