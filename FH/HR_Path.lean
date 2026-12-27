/-
FH.HR_Path (second encoding of Parts H, I): statements of Lemmas H.6 (H8), H.7, H.8, H.9 (H12), H.10, H.12 (lines 2268-2378).
The objects of Part C enter as DATA, `Path`: the path law `ℙ`, the primitives of `K_i, A_i, C_i`, of the total variations of the corrections, `B_x`,
and the numbers `‖Φ_X‖_jet`.  Nothing about them is assumed in the structure; each lemma is a `def … : Prop` on a family of such data.
NOT ENCODED: (1) that the data are those built from `Φ_X` with the probes `a, z, l, v` (FH.C_Defs has no probes), hence the formula (H10), the
equality of kernels in H.7, and the zero sums H.8(a); (2) `W_vv`, `W_lv` and (H20), steps inside the proof of H.12.
Time: cell number `k < J`, position `s ∈ [0,1]`; `K i k s ω` counts the events of bond `i` in `(k, k+s]`.
-/
import FH.HR_I5
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Matrix
noncomputable section
namespace FH.HR
open FH.HI

/-- data at one point `(R₀, ε, L, β, μ)` -/
structure Path (L : ℕ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  ℙ : Measure Ω
  J : ℕ
  /-- primitives of the ordinary events, of `A_e`, `C_e`, of the total variation of the corrections -/
  K : Link L → ℕ → ℝ → Ω → ℝ
  A : Link L → ℕ → ℝ → Ω → ℝ
  C : Link L → ℕ → ℝ → Ω → ℝ
  Dl : Link L → ℕ → ℝ → Ω → ℝ
  /-- `B_x`, right-continuous version, and its left limit -/
  B : Site L → ℕ → ℝ → Ω → ℝ
  Bl : Site L → ℕ → ℝ → Ω → ℝ
  /-- `‖Φ_X‖_jet` and stage, `X` a set of cells `(x, k)` -/
  jet : Finset (Site L × ℕ) → ℝ
  stage : Finset (Site L × ℕ) → ℕ
attribute [instance] Path.ms

namespace Path
variable {L : ℕ} [NeZero L] (Q : Path L)
/-- increment on `(s,t]` -/
def inc (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (i : Link L) (k : ℕ) (s t : ℝ) (ω : Q.Ω) : ℝ := F i k t ω - F i k s ω
/-- `X(I) = ∑ w_i D_i(I)` -/
def X (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (w : Link L → ℝ) (k : ℕ) (s t : ℝ) (ω : Q.Ω) : ℝ := ∑ i, w i * Q.inc F i k s t ω
/-- `(𝔼 sup_{s,t ∈ 𝒯} |G s t|²)^{1/2} ≤ b`: through a measurable square-integrable majorant.  READING of the outer expectation of a supremum. -/
def SupL2 (G : ℝ → ℝ → Q.Ω → ℝ) (b : ℝ) : Prop := ∃ g : Q.Ω → ℝ, Integrable (fun ω => g ω ^ 2) Q.ℙ ∧
  (∀ᵐ ω ∂Q.ℙ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → |G s t ω| ≤ g ω) ∧ 0 ≤ b ∧ ∫ ω, g ω ^ 2 ∂Q.ℙ ≤ b ^ 2
/-- what "path law, counts, total variations" mean -/
structure Wf : Prop where
  prob : IsProbabilityMeasure Q.ℙ
  mono : ∀ i k ω s t, 0 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ Q.inc Q.K i k s t ω ∧ 0 ≤ Q.inc Q.Dl i k s t ω
  meas : ∀ i k s, 0 ≤ s → s ≤ 1 → Measurable (Q.K i k s) ∧ Measurable (Q.A i k s) ∧ Measurable (Q.C i k s) ∧ Measurable (Q.Dl i k s)
  /-- `A` is `u`, `C` is `j` at the events (`|u|, |j| ≤ 2`), plus a correction of variation `Δ` -/
  bare : ∀ i k ω s t, 0 ≤ s → s ≤ t → t ≤ 1 → |Q.inc Q.A i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω ∧
    |Q.inc Q.C i k s t ω| ≤ 2 * Q.inc Q.K i k s t ω + Q.inc Q.Dl i k s t ω
/-- a partition of the cell into `n` intervals of length `≤ δ` -/
structure Part (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ) : Prop where
  z : τ 0 = 0
  o : τ n = 1
  mono : ∀ m < n, τ m ≤ τ (m+1)
  mesh : ∀ m < n, τ (m+1) - τ m ≤ δ
end Path

/-- parameters of a family; `R₀` and what the exponents fix (`ν_t`) -/
structure Pt where
  R₀ : ℝ
  ε : ℝ
  L : ℕ
  [nz : NeZero L]
  β : ℝ
  μ : ℝ
attribute [instance] Pt.nz
abbrev Fam := (p : Pt) → Path p.L
/-- the points at which Part H works: `ε ≤ e1(R₀)`, `L ≥ L1(R₀)`, slope in the window, allowed `β` -/
def Dom (D : Local) (μs c Cβ Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ) (p : Pt) : Prop :=
  Rm ≤ p.R₀ ∧ 0 < p.ε ∧ p.ε ≤ e1 p.R₀ ∧ Even p.L ∧ 4 ≤ p.L ∧ L1 p.R₀ ≤ p.L ∧ |p.μ| ≤ μs ∧ Allowed D.τ p.L p.β ∧ (BLow p.L p.β ∨ BHigh c Cβ p.L p.β)

/-- `δ_{i,k}` of (H8), `R_j = R₀ ϱ^j`; `D1` absolute -/
def dlt (Ck D1 νt rh R₀ : ℝ) (i k : ℕ) : ℝ := ∑' j : ℕ, if i ≤ j then Ck * (R₀ * rh^j) ^ (D1 + 9 + k) * Real.exp (-((R₀ * rh^j) ^ νt)) else 0
/-- **Lemma H.6**, conclusion (H8): `D1` absolute, `C_k` before `R₀`.  The claim on the `G_A` and their book values is NOT ENCODED. -/
def H_6 (D : Local) (Q : Fam) (νt rh μs c Cβ : ℝ) : Prop := ∃ D1 : ℝ, ∀ k : ℕ, ∃ Ck > 0, ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
  ∀ p, Dom D μs c Cβ Rm e1 L1 p → ∀ (i : ℕ) (z : Site p.L × ℕ) (S : Finset (Finset (Site p.L × ℕ))), (∀ X ∈ S, z ∈ X ∧ i ≤ (Q p).stage X) →
    ∑ X ∈ S, (1 + (X.sup fun a => X.sup fun b => max (dinf (a.1 - b.1)) (max (a.2 - b.2) (b.2 - a.2)) : ℕ) : ℝ)^k * (Q p).jet X ≤ dlt Ck D1 νt rh p.R₀ i k
/-- `δ₀ → 0` as `R₀ → ∞` -/
def H_6_lim (Ck D1 νt rh : ℝ) (k0 : ℕ) : Prop := Filter.Tendsto (fun R₀ => dlt Ck D1 νt rh R₀ 0 k0) Filter.atTop (nhds 0)

/-- **Lemma H.7**, the part without kernels: `Z^ex(0) = Z^Φ_per (1 + O(η₁))`, `η₁ ≤ N^{-40}`; `Zper p` is the effective trace, given -/
def H_7 (D : Local) (Zper η1 : Pt → ℝ) (μs c Cβ : ℝ) : Prop := ∃ (C : ℝ) (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
  ∀ p, Dom D μs c Cβ Rm e1 L1 p → 0 ≤ η1 p ∧ η1 p ≤ (Nn p.L ^ 40)⁻¹ ∧ 0 < Zper p ∧
    |(pf p.β (Hmu D p.L p.ε p.μ))^2 / Zper p - 1| ≤ C * η1 p

/-- **Lemma H.8(b)**, (H11), inside one cell.  (a) is NOT ENCODED. -/
def H_8b (Q : Fam) : Prop := ∀ (p : Pt) (g : Site p.L → ℝ) (k : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 → ∀ᵐ ω ∂(Q p).ℙ,
  ∑ x, g x * ((Q p).B x k t ω - (Q p).B x k s ω) = ∑ e : Link p.L, (g e.snd - g e.fst) * (Q p).inc (Q p).C e k s t ω

/-- `ϖ(δ)` of (H12) -/
def varpi (Cs cs νt δ₀ R₀ δ : ℝ) : ℝ := (if R₀ ≤ |Real.log δ| ^ ((1:ℝ)/4) then δ * Real.exp (Cs * |Real.log δ| ^ ((3:ℝ)/4)) else 0) +
  min δ₀ (Cs * Real.exp (-(cs * |Real.log δ| ^ (νt/4))))
/-- **Lemma H.9**, (H12): `C_*, c_*` before `R₀` -/
def H_9 (D : Local) (Q : Fam) (δ₀ : ℝ → ℝ) (νt μs c Cβ : ℝ) (Cs cs : ℝ) : Prop := 0 < Cs ∧ 0 < cs ∧ ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
  ∀ p, Dom D μs c Cβ Rm e1 L1 p → ∀ i k ω s t, 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 → (Q p).inc (Q p).Dl i k s t ω ≤ varpi Cs cs νt (δ₀ p.R₀) p.R₀ (t - s)

/-- **Lemma H.10**.  `C` microscopic, `Cs` before `R₀`; for `D = A` and `D = C`.  In (d) `q = 1 + 4/ν_t`. -/
def H_10 (D : Local) (Q : Fam) (δ₀ : ℝ → ℝ) (η1 : Pt → ℝ) (νt μs c Cβ C Cs cs : ℝ) : Prop := 0 < C ∧ 0 < Cs ∧ ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
  ∀ p, Dom D μs c Cβ Rm e1 L1 p → δ₀ p.R₀ ≤ 1 → ∀ k < (Q p).J,
    (∀ i, ∫ ω, (Q p).inc (Q p).K i k 0 1 ω ∂(Q p).ℙ ≤ C) ∧
    (∀ (w : Link p.L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → δ ≤ 1/2 → Path.Part n τ δ →
      ∑ m ∈ Finset.range n, ∫ ω, ((Q p).X (Q p).K w k (τ m) (τ (m+1)) ω)^2 ∂(Q p).ℙ ≤
        C * ∑ i, w i ^ 2 + C * (δ + varpi Cs cs νt (δ₀ p.R₀) p.R₀ δ + η1 p) * (∑ i, |w i|)^2) ∧
    ∀ F, (F = (Q p).A ∨ F = (Q p).C) →
      (∀ (w : Link p.L → ℝ) (n : ℕ) (τ : ℕ → ℝ) (δ : ℝ), Path.Part n τ δ →
        ∑ m ∈ Finset.range n, ∫ ω, ((Q p).X F w k (τ m) (τ (m+1)) ω)^2 ∂(Q p).ℙ ≤ C * ∑ i, w i ^ 2 + C * η1 p * (∑ i, |w i|)^2) ∧
      ∀ (w : Link p.L → ℝ) (ϱ : ℝ), 1 ≤ ϱ → ϱ ≤ C * p.L → ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ C * ϱ^2 →
        (Q p).SupL2 (fun s t ω => (Q p).X F w k s t ω) (Cs * Real.log (2 + ϱ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i ^ 2))

/-- `R_i(t) = ∑ f_{ix} B_x(t) - d_i` -/
def Rt {L : ℕ} [NeZero L] (Q : Path L) (f : Link L → Site L → ℝ) (d : Link L → ℝ) (i : Link L) (k : ℕ) (s : ℝ) (ω : Q.Ω) : ℝ := ∑ x, f i x * Q.B x k s ω - d i
/-- `R_i^mid` -/
def Rmid {L : ℕ} [NeZero L] (Q : Path L) (f : Link L → Site L → ℝ) (d : Link L → ℝ) (i : Link L) (k : ℕ) (s : ℝ) (ω : Q.Ω) : ℝ :=
  ∑ x, f i x * ((Q.B x k s ω + Q.Bl x k s ω) / 2) - d i
/-- `𝓜 = Nβ + β ∑ ⟨𝒲_i²⟩₂`, the exact doubled Gibbs state -/
def MM (D : Local) (p : Pt) (f : Link p.L → Site p.L → ℝ) (d : Link p.L → ℝ) : ℝ :=
  Nn p.L * p.β + p.β * ∑ i, (gib p.β (two (Hmu D p.L p.ε p.μ)) (Wfld f d i * Wfld f d i)).re
/-- **Lemma H.12**, (H18), (H19).  `C` microscopic, `Cs` before `R₀`.  `ev p i k ω`: the finite list of event times of bond `i` in cell `k`, so that
`∫ (R^mid)² dK` is a sum over it.  In (H18) `ℓ, u, p` are those of (H17). -/
def H_12 (D : Local) (ℓ : ℝ × ℝ → ℝ) (Q : Fam) (ev : (p : Pt) → Link p.L → ℕ → (Q p).Ω → Finset ℝ) (δ₀ : ℝ → ℝ) (μs c Cβ C Cs : ℝ) : Prop :=
  0 < C ∧ 0 < Cs ∧ ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
  ∀ p, Dom D μs c Cβ Rm e1 L1 p → ∀ (r : Site p.L) (u : ℝ), PU r u → ∀ f : Link p.L → Site p.L → ℝ,
    (f = (fun e x => (fker ℓ (u^8) r e x).re) ∨ f = fun e x => (fker ℓ (u^8) r e x).im) → ∀ d : Link p.L → ℝ, (∀ e, |d e| ≤ (Nn p.L)^5) →
    (∀ k < (Q p).J, (∀ x y, (Q p).SupL2 (fun s t ω => (Q p).X (Q p).A (fun i => f i x - f i y) k s t ω) (Cs * dinf (x - y))) ∧
      ∀ i, (Q p).SupL2 (fun s t ω => Rt (Q p) f d i k t ω - Rt (Q p) f d i k s ω) (Real.sqrt Cs)) ∧
    (∃ S : Link p.L → ℕ → ℝ, (∀ i, ∀ k < (Q p).J, 0 ≤ S i k ∧ (Q p).SupL2 (fun s _ ω => Rt (Q p) f d i k s ω) (S i k)) ∧
      ∑ i, ∑ k ∈ Finset.range (Q p).J, S i k ^ 2 ≤ Cs * MM D p f d) ∧
    ∑ i, ∑ k ∈ Finset.range (Q p).J, ∫ ω, ∑ s ∈ ev p i k ω, (Rmid (Q p) f d i k s ω)^2 ∂(Q p).ℙ ≤ (C + Cs * δ₀ p.R₀) * MM D p f d

/-- second part of (H18) from (H11): the oscillation of `R_i` is the variable `X(I)` of `C` with the row gradient as weight -/
theorem osc_eq {Q : Fam} (h : H_8b Q) (p : Pt) (f : Link p.L → Site p.L → ℝ) (d : Link p.L → ℝ) (i : Link p.L) (k : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ 1) :
    ∀ᵐ ω ∂(Q p).ℙ, Rt (Q p) f d i k t ω - Rt (Q p) f d i k s ω = (Q p).X (Q p).C (fun e => f i e.snd - f i e.fst) k s t ω := by
  filter_upwards [h p (f i) k s t h0 h1 h2] with ω hω
  unfold Rt Path.X; rw [← hω, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring
/-- the data can satisfy the pathwise statements with `K = 0`: `Wf`, H.8(b), H.9 are not contradictory -/
def zeroPath (L : ℕ) : Path L where
  Ω := Unit
  ℙ := Measure.dirac ()
  J := 1
  K := fun _ _ _ _ => 0
  A := fun _ _ _ _ => 0
  C := fun _ _ _ _ => 0
  Dl := fun _ _ _ _ => 0
  B := fun _ _ _ _ => 0
  Bl := fun _ _ _ _ => 0
  jet := fun _ => 0
  stage := fun _ => 0
theorem zero_ok : (∀ L (_ : NeZero L), (zeroPath L).Wf) ∧ H_8b (fun p => zeroPath p.L) := by
  constructor
  · intro L _
    refine ⟨by unfold zeroPath; infer_instance, ?_, ?_, ?_⟩
    · intro i k ω s t _ _ _; simp [Path.inc, zeroPath]
    · intro i k s _ _; exact ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
    · intro i k ω s t _ _ _; simp [Path.inc, zeroPath]
  · intro p g k s t _ _ _; exact Filter.Eventually.of_forall fun ω => by simp [Path.inc, zeroPath]
#print axioms osc_eq
#print axioms zero_ok
end FH.HR
