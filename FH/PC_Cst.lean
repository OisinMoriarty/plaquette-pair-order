/-
FH.PC_Cst: **the constants of C.4 exist: `FH.PB.CstB` for the definite choice `cstD`** (`cstB_ex`), in the order of the text: `C_v, K, C_n` first (`K ≤ ϱ` is a condition on `ϱ`, line "ϱ ≥ max(134/b_*, K, …)"), `ϱ, ν_t, M` from the list `F`, `κ = Λ + 2` after `Λ` (`C_cl = Λ + 1`), `r₀, ε₀` last. `c₀ = 1/2`, `C_P = 200`, `c_* = y_* = 1/8`.
`cstB_item3`: for the class `FH.R4.item3 T` of 0.8 item 3 as soon as `K ≤ 26800` or `T.rt ≥ K`; `cstB_T`: such a `T` with `T.Ok` exists for every `K`. The number `C_v = 256` is the one of `pmB_ball_card`. No axioms, no `sorry`.
-/
import FH.PB_A7
import FH.PB_Geo
import FH.R4_Item3
open FHG FH.PA FH.PB
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC
/-- **the constants of C.4** -/
def cstD (Cf : ℝ → ℝ) (Cv K Cn : ℝ) : CstF := fun F _ Λ r e =>
  { κ := max (Λ + 1) 0 + 1, c₀ := 1 / 2, ϱ := F.rh, ν := F.νt, Mt := F.M, CP := 200, Cv := Cv, K := K, Cn := Cn, Clow := 0, Ccl := Λ + 1, ccl := 1, cs := 1 / 8, ys := 1 / 8, C4 := max (Cf Cv) 1, r₀ := r, ε₀ := e }
section
variable [FHGR.U.Item3]
theorem cstB_ex (Cf : ℝ → ℝ) (D : HI.Local) {Cv K Cn : ℝ} (v1 : 1 ≤ Cv) (v2 : Cv ≤ 10 ^ 8) (k1 : 1 ≤ K) (n0 : 0 ≤ Cn) (hr : ∀ F : Fix3, FHGR.U.Adm3 F → 26800 ≤ F.rh ∧ K ≤ F.rh) (t : Fix3 → Thr) : CstB Cf D (cstD Cf Cv K Cn) t := by
  refine ⟨Cv, v1, fun F hF _ => ⟨max (Cf Cv) 1, le_max_left _ _, fun q hq => ⟨⟨?_, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  have hs := (FHGR.U.Adm3.ok hF).s
  obtain ⟨h1, h2⟩ := hr F hF
  have r1 : 1 ≤ q.r₀ := (Real.one_le_exp (by positivity)).trans hq.r
  constructor <;> simp only [cq, cstD]
  · norm_num
  · exact le_rfl
  · exact v1
  · exact k1
  · refine ⟨by linarith, h2, by linarith, ?_⟩
    have : (26800 : ℝ) ^ 3 ≤ F.rh ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    refine le_trans ?_ this
    linarith
  · exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩
  · norm_num
  · norm_num
  · exact ⟨n0, le_rfl, r1, hq.e0.1, le_max_right _ _⟩
end
/-- for the class of 0.8 item 3 with (D1) -/
theorem cstB_item3 (T : FH.R4.Tl) (Cf : ℝ → ℝ) (D : HI.Local) {K Cn : ℝ} (k1 : 1 ≤ K) (n0 : 0 ≤ Cn) (hK : K ≤ 26800 ∨ ∀ x, K ≤ T.rt x) (t : Fix3 → Thr) : @CstB (FH.R4.item3 T) Cf D (cstD Cf 256 K Cn) t := by
  refine @cstB_ex (FH.R4.item3 T) Cf D _ _ _ (by norm_num) (by norm_num) k1 n0 (fun F hF => ?_) t
  have h : FH.R4.Itm T F := by unfold FHGR.U.Adm3 at hF; exact hF
  exact ⟨h.rho, hK.elim (fun a => a.trans h.rho) fun a => (a _).trans h.rhot⟩
/-- `K` may be any number fixed before `ϱ` -/
theorem cstB_T (T : FH.R4.Tl) (hT : T.Ok) (K : ℝ) : ∃ T' : FH.R4.Tl, T'.Ok ∧ (∀ x, K ≤ T'.rt x) ∧ ∀ F, FH.R4.Itm T' F → FH.R4.Itm T F :=
  ⟨{ T with rt := fun x => max K (T.rt x) }, ⟨hT.Cra, hT.Cgen, hT.cP, hT.hs⟩, fun _ => le_max_left _ _,
    fun F h => ⟨h.ok, h.h0le, h.hh, h.hB, h.cB, h.BcP, h.Bdy, h.C0, h.rho, h.rhoK, (le_max_right _ _).trans h.rhot⟩⟩
end FH.PC
#print axioms FH.PC.cstB_item3
#print axioms FH.PC.cstB_T
