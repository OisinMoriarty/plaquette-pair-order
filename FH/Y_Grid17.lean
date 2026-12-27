/-
FH.Y_Grid17: `Core_grid17v` (corrected) from `Field17` and the corrected `Grid_ports`. The proof is that of FH.DX_Grid17.
No axioms, no `sorry`.
-/
import FH.Y_D17
import FH.DX_Grid17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y
open FH FH.DR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- **Grid_ports**, corrected (through `Grid17Ok`), (finite part and gluing). `C₀` is absolute (it is chosen before `Λ`). For fixed real data on a fixed mesh and every `κ > 0`
the grid exists for large `D` with anchors `≤ a(C₀ b + κ)`; every cube is used at most once. -/
def Grid_ports (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) (Ok : State → ℝ → Prop) : Prop := ∃ C₀ : ℝ, 0 ≤ C₀ ∧
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ (N : ℕ) (v : Fin N → V3_D) (ε' : ℝ), 0 < ε' → ∀ j ≥ 3, ∀ (g : ℕ × ℕ × ℕ → Face → ℝ) (b : ℕ × ℕ × ℕ → ℝ) (K : Finset (ℕ × ℕ × ℕ))
      (kE : ℕ × ℕ × ℕ → Fin N), CubeField l j g b → ExpCubes j g v ε' K kE →
    ∃ (Nc : ℕ) (Hb Cm Eg Cs : ℝ), 0 ≤ Cm ∧ ∀ κ > 0, ∀ᶠ n in atTop, ∃ G : Grid17 N,
      let P := (R.S n).P; let D := R.D n; let a := aR P D
      Grid17Ok Pal P c D a ε' Hb Cm (max Csep Cs) j Nc v (Q n) (lam n) G ∧ DR.Glue17v (R.S n) D Eg G (Q n) (lam n) (ext n) ∧
      ∃ (cE : Fin G.nE → ℕ × ℕ × ℕ) (cU : Fin G.nU → ℕ × ℕ × ℕ) (cV : Fin G.nV → ℕ × ℕ × ℕ) (cW : Fin G.nW → ℕ × ℕ × ℕ),
        Function.Injective cE ∧ (∀ i, cE i ∈ K ∧ kE (cE i) = G.kE i ∧ (G.E i).vol ≤ (1 + κ) * (D ^ 3 / 8 ^ j)) ∧
        (∀ i, 0 ≤ b (cU i) ∧ G.JU i ≤ a * (C₀ * b (cU i) + κ)) ∧ (∀ i, 0 ≤ b (cV i) ∧ G.JV i ≤ a * (C₀ * b (cV i) + κ)) ∧
        (∀ i, 0 ≤ b (cW i) ∧ G.HW i ≤ a * (C₀ * b (cW i) + κ)) ∧
        ∀ w : ℕ × ℕ × ℕ → ℝ, (∀ k, 0 ≤ w k) →
          ∑ i, w (cU i) * (G.U i).s ^ 3 + ∑ i, w (cV i) * (G.V i).s ^ 3 + ∑ i, w (cW i) * (G.W i).s ^ 3 ≤
            ∑ k ∈ cubes j \ K, w k * (D ^ 3 / 8 ^ j)

set_option maxHeartbeats 1000000 in
/-- **`Core_grid17v` from its two parts.** -/
theorem Core_grid17v_of {cper C₃ Cq : ℝ} (hcper : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (hF : Field17)
    (hG : Grid_ports A P₀ c Pal Ok) : Core_grid17v A P₀ c Pal Ok := by
  intro R hOk qj q hq Q lam ext A₅ Csep l hQ hcl hflux htot C₁ hC₁ Λ hΛ
  have hE1 : E1 q := by
    obtain ⟨_, _, h1, h2, _⟩ := h16 R hOk qj q hq
    exact ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩
  have hE14 : E14 l := E14_limitA R Q lam l (fun n => ⟨(hQ n).1, (hQ n).2.1⟩) (fun n => (hcl n).1) hflux
  obtain ⟨C₀, hC₀, hG⟩ := hG
  obtain ⟨C₂, hC₂0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC₁
  have hCC : C₂ < C₁ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₂0).1 h2
  obtain ⟨Mv, hMv, ε₁, hε₁, hF⟩ := hF q hE1 l hE14 htot C₂ h1 (2 * Λ * C₀ ^ 2) (by positivity)
  refine ⟨Mv, hMv, ε₁, hε₁, fun ε' hε' => ?_⟩
  obtain ⟨N, z, v, hzv, hF⟩ := hF ε' hε'
  refine ⟨N, z, v, hzv, fun j₁ => ?_⟩
  obtain ⟨j, hj, g, b, K, kE, hfld, hexp, hcost⟩ := hF (max j₁ 3)
  obtain ⟨Nc, Hb, Cm, Eg, Cs, hCm, hG⟩ := hG R hOk Q lam ext A₅ Csep l hQ hcl hflux htot N v ε' hε' j (le_trans (le_max_right _ _) hj)
    g b K kE hfld hexp
  refine ⟨j, le_trans (le_max_left _ _) hj, Nc, Hb, Cm, Eg, Cs, hCm, ?_⟩
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  set pE : ℕ × ℕ × ℕ → ℝ := fun k => qstar q (v (kE k)) + ε₁ with hpE
  have hpE0 : ∀ k, 0 ≤ pE k := fun k => add_nonneg (qstar_nonneg hE1 _) hε₁.le
  set Sg := (∑ k ∈ K, pE k) / 8 ^ j with hSg
  have hSg0 : 0 ≤ Sg := div_nonneg (Finset.sum_nonneg fun k _ => hpE0 k) h8.le
  obtain ⟨κ, hκ, hκ1⟩ : ∃ κ > 0, κ * Sg + 2 * Λ * κ ^ 2 ≤ C₁ - C₂ := by
    have hd : 0 < C₁ - C₂ := by linarith
    refine ⟨min 1 ((C₁ - C₂) / (Sg + 2 * Λ + 1)), lt_min one_pos (by positivity), ?_⟩
    set κ := min 1 ((C₁ - C₂) / (Sg + 2 * Λ + 1))
    have k0 : 0 < κ := lt_min one_pos (by positivity)
    have k1 : κ ≤ 1 := min_le_left _ _
    have k2 : κ * (Sg + 2 * Λ + 1) ≤ C₁ - C₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have k3 : κ ^ 2 ≤ κ := by nlinarith
    have k4 : 2 * Λ * κ ^ 2 ≤ 2 * Λ * κ := by gcongr
    nlinarith
  filter_upwards [hG κ hκ] with n hn
  obtain ⟨G, hok, hglue, cE, cU, cV, cW, hinj, h1E, h1U, h1V, h1W, hw⟩ := hn
  refine ⟨G, hok, hglue, ?_⟩
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have hs : ∀ {W : Box}, CellOk c (R.D n) j W → 0 ≤ W.s := fun h => le_trans (by positivity) h.2.1
  have hb := budget (vE := fun i => (G.E i).vol) (sU := fun i => (G.U i).s) (sV := fun i => (G.V i).s) (sW := fun i => (G.W i).s)
    (a := aR (R.S n).P (R.D n)) (X := R.D n ^ 3 / 8 ^ j) (by positivity) hκ.le hΛ hpE0 hinj (fun i => ⟨(h1E i).1, (h1E i).2.2⟩)
    (fun i => hs (hok.regular i).1) (fun i => hs (hok.inherited i).1) (fun i => hs (hok.raw i).1)
    (fun i => ⟨(abs_nonneg _).trans ((hok.regular i).2.1 .tlo), (h1U i).2⟩) (fun i => ⟨(hok.inherited i).2.1, (h1V i).2⟩)
    (fun i => ⟨(hok.raw i).2.2.1, (h1W i).2⟩) hw
  have e1 : ∀ i, pE (cE i) = qstar q (v (G.kE i)) + ε₁ := fun i => by simp only [hpE, (h1E i).2.1]
  simp only [e1] at hb
  refine hb.trans ?_
  have hc : ((cubes j \ K).card : ℝ) ≤ 8 ^ j := by
    rw [← card_cubes]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  rw [← Finset.sum_div, ← Finset.sum_div] at hcost
  have hT : aR (R.S n).P (R.D n) ^ 2 * (R.D n ^ 3 / 8 ^ j) = TR (R.S n).P (R.D n) / 8 ^ j := by unfold TR; ring
  have hTp : 0 ≤ TR (R.S n).P (R.D n) := by unfold TR aR; positivity
  rw [hT]
  set SO := ∑ k ∈ cubes j \ K, b k ^ 2
  calc TR (R.S n).P (R.D n) / 8 ^ j * ((1 + κ) * ∑ k ∈ K, pE k + 2 * Λ * C₀ ^ 2 * SO + 2 * Λ * κ ^ 2 * (cubes j \ K).card)
      ≤ TR (R.S n).P (R.D n) / 8 ^ j * ((1 + κ) * ∑ k ∈ K, pE k + 2 * Λ * C₀ ^ 2 * SO + 2 * Λ * κ ^ 2 * 8 ^ j) := by gcongr
    _ = TR (R.S n).P (R.D n) * ((Sg + 2 * Λ * C₀ ^ 2 * (SO / 8 ^ j)) + (κ * Sg + 2 * Λ * κ ^ 2)) := by rw [hSg]; field_simp; ring
    _ ≤ TR (R.S n).P (R.D n) * (C₂ + (C₁ - C₂)) := by gcongr
    _ = _ := by ring


#print axioms Core_grid17v_of
end FH.Y
