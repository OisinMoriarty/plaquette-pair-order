/-
FH.F4_Bare: **the bare bound (F8) and its matrix form (F8')** (proof of Lemma F.4, l. 3611-3614), for the model's own kernels: open or conditional exterior, constant field `|b| ≤ 1`, every wall record with sites and times in the box,
graph and flags. `PTie`: the hypothesis on `p` ("|p-p_*| ≤ Cε₀", after (D1)), against the pure layers on open rectangles. `f8_of`: the field `f8` of `FH.KQ.In16`. No axioms, no `sorry`.
-/
import FH.F4_Spec
import FH.KQ_J16
import FH.HX_WR
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.F4
open FH FH.HX FH.HX.Pm FH.BR
local notation "er" => ENNReal.ofReal
/-- `p ≥ p_* - c ε₀`, where `p_*` is twice `τ` times the energy density of one pure layer: stated on every open rectangle (its energy per site is at least the infinite-volume one) -/
def PTie (P : Params) (cp : ℝ) : Prop := ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → -(2 * P.τ * FHG.minE (Hr (oS a b))) ≤ (P.p + cp * P.ε₀) * (a * b)
/-- the sites of a box as a rectangle -/
def eQ (Q : Box) : {x // x ∈ Q.sites} ≃ (oS Q.L1 Q.L2).V where
  toFun x := (⟨(x.1.1 - Q.x1).toNat, by have := x.2; simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at this; show _ < Q.L1; omega⟩,
    ⟨(x.1.2 - Q.x2).toNat, by have := x.2; simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at this; show _ < Q.L2; omega⟩)
  invFun v := ⟨(Q.x1 + v.1.1, Q.x2 + v.2.1), by
    have h1 : v.1.1 < Q.L1 := v.1.2; have h2 : v.2.1 < Q.L2 := v.2.2
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico]; omega⟩
  left_inv x := by
    have := x.2; simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at this
    apply Subtype.ext; apply Prod.ext
    · show Q.x1 + ((x.1.1 - Q.x1).toNat : ℤ) = x.1.1; omega
    · show Q.x2 + ((x.1.2 - Q.x2).toNat : ℤ) = x.1.2; omega
  right_inv v := by
    apply Prod.ext <;> apply Fin.ext
    · show (Q.x1 + (v.1.1 : ℤ) - Q.x1).toNat = v.1.1; omega
    · show (Q.x2 + (v.2.1 : ℤ) - Q.x2).toNat = v.2.1; omega
theorem eQ_nb (Q : Box) (x : {x // x ∈ Q.sites}) (h : Bool) (y : {x // x ∈ Q.sites}) : pb (eQ Q) (oS Q.L1 Q.L2).nb x h = some y ↔ (y : Site) = nbr x h := by
  unfold pb; rw [Option.map_eq_some_iff]
  have mx := x.2; have my := y.2
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at mx my
  have x1 : ((eQ Q x).1.1 : ℕ) = (x.1.1 - Q.x1).toNat := rfl
  have x2 : ((eQ Q x).2.1 : ℕ) = (x.1.2 - Q.x2).toNat := rfl
  constructor
  · rintro ⟨v, hv, rfl⟩
    have s1 : ((eQ Q).symm v : Site).1 = Q.x1 + v.1.1 := rfl
    have s2 : ((eQ Q).symm v : Site).2 = Q.x2 + v.2.1 := rfl
    unfold FHG.Shape.nb at hv
    cases h
    · rw [if_neg Bool.false_ne_true] at hv
      by_cases k : (eQ Q x).2.1 + 1 < (oS Q.L1 Q.L2).b
      · rw [dif_pos k] at hv; have e := Option.some.inj hv
        have e1 := congrArg (fun z => z.1.1) e; have e2 := congrArg (fun z => z.2.1) e; simp only [] at e1 e2
        apply Prod.ext
        · rw [s1]; show _ = x.1.1; omega
        · rw [s2]; show _ = x.1.2 + 1; omega
      · rw [dif_neg k] at hv; exact absurd hv (by simp [oS])
    · rw [if_pos rfl] at hv
      by_cases k : (eQ Q x).1.1 + 1 < (oS Q.L1 Q.L2).a
      · rw [dif_pos k] at hv; have e := Option.some.inj hv
        have e1 := congrArg (fun z => z.1.1) e; have e2 := congrArg (fun z => z.2.1) e; simp only [] at e1 e2
        apply Prod.ext
        · rw [s1]; show _ = x.1.1 + 1; omega
        · rw [s2]; show _ = x.1.2; omega
      · rw [dif_neg k] at hv; exact absurd hv (by simp [oS])
  · intro e
    refine ⟨eQ Q y, ?_, Equiv.symm_apply_apply _ _⟩
    have y1 : ((eQ Q y).1.1 : ℕ) = (y.1.1 - Q.x1).toNat := rfl
    have y2 : ((eQ Q y).2.1 : ℕ) = (y.1.2 - Q.x2).toNat := rfl
    unfold FHG.Shape.nb
    cases h
    · have e1 : y.1.1 = x.1.1 := by have := congrArg Prod.fst e; simpa [nbr] using this
      have e2 : y.1.2 = x.1.2 + 1 := by have := congrArg Prod.snd e; simpa [nbr] using this
      have k : (eQ Q x).2.1 + 1 < (oS Q.L1 Q.L2).b := by show (eQ Q x).2.1 + 1 < Q.L2; omega
      rw [if_neg Bool.false_ne_true, dif_pos k]; congr 1
      apply Prod.ext <;> apply Fin.ext
      · show (eQ Q x).1.1 = (eQ Q y).1.1; omega
      · show (eQ Q x).2.1 + 1 = (eQ Q y).2.1; omega
    · have e1 : y.1.1 = x.1.1 + 1 := by have := congrArg Prod.fst e; simpa [nbr] using this
      have e2 : y.1.2 = x.1.2 := by have := congrArg Prod.snd e; simpa [nbr] using this
      have k : (eQ Q x).1.1 + 1 < (oS Q.L1 Q.L2).a := by show (eQ Q x).1.1 + 1 < Q.L1; omega
      rw [if_pos rfl, dif_pos k]; congr 1
      apply Prod.ext <;> apply Fin.ext
      · show (eQ Q x).1.1 + 1 = (eQ Q y).1.1; omega
      · show (eQ Q x).2.1 = (eQ Q y).2.1; omega
theorem card_sites (Q : Box) : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
/-- hypotheses on the parameters: the windows of D.0 and the value of `p` -/
structure POk (P : Params) (τ cμ cp : ℝ) : Prop where
  tau : P.τ = τ
  e0 : 0 ≤ P.ε₀
  mu : |P.μ| ≤ cμ * P.ε₀
  nu : |P.ν - 1| ^ 2 ≤ cμ * P.ε₀
  tie : PTie P cp
/-- the exponent of (F8) without the potential and the graph; `(L₁+L₂)·len` is the area of the lateral faces up to a factor 2 -/
def bE (P : Params) (Cb C0 g : ℝ) (b : Fin 3 → ℝ) (Q : Box) : ℝ := P.p * Q.vol + Cb * n3 b ^ 2 * Q.vol + C0 * (P.ε₀ + g) * Q.vol + C0 * ((Q.L1 + Q.L2) * Q.len)
/-- **the generator of a box**: `Cb` depends on `τ` only -/
theorem gen_box {τ : ℝ} (hτ : 0 < τ) : ∃ Cb > 0, ∀ cμ cp : ℝ, 0 ≤ cμ → 0 ≤ cp → ∃ C0 > 0, ∀ P : Params, POk P τ cμ cp → ∀ g, 0 ≤ g → ∀ (b : Fin 3 → ℝ) (Q : Box), n3 b ≤ 1 →
    ∃ Λ, Fm P g b Q.sites Λ ∧ -(b 2 * (P.ν * Q.vol)) + Λ * Q.len ≤ bE P Cb C0 g b Q := by
  obtain ⟨c, c0, C, hC, H⟩ := H2_shape
  refine ⟨16 * τ + 1 / (2 * c * τ) + 1 / 2, by positivity, fun cμ cp hcμ hcp => ⟨cμ / 2 + cp + 2 * τ * cμ + 16 * Real.sqrt 2 * τ + 2 * τ * (C + 3), by positivity, fun P hP g hg b Q hb => ?_⟩⟩
  have ln := Q.hlen
  have L10 : (0:ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have L20 : (0:ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have e0 := hP.e0
  by_cases hL : 1 ≤ Q.L1 ∧ 1 ≤ Q.L2
  swap
  · have z : (Q.L1 : ℝ) * Q.L2 = 0 := by
      rcases Nat.eq_zero_or_pos Q.L1 with h | h
      · rw [h]; simp
      · rcases Nat.eq_zero_or_pos Q.L2 with h' | h'
        · rw [h']; simp
        · exact absurd ⟨h, h'⟩ hL
    have ce : Q.sites = ∅ := by
      rw [← Finset.card_eq_zero]; have := card_sites Q; rw [z] at this; exact_mod_cast this
    have v0 : Q.vol = 0 := by unfold Box.vol; rw [z, zero_mul]
    refine ⟨0, fun f => ?_, ?_⟩
    · have : MR Q.sites (vE P b Q.sites) (kE P g b Q.sites) f = 0 := by
        ext σ
        show gn _ _ _ _ f σ = 0
        rw [gn_ap]
        have a : vE P b Q.sites (exw Q.sites σ) = 0 := by
          unfold vE count; rw [Finset.sum_eq_zero fun x hx => absurd hx (by rw [ce]; simp)]; simp
        rw [a, zero_mul, zero_add]
        refine Finset.sum_eq_zero fun e _ => ?_
        have : ¬ e.ok Q.sites := by rw [ce]; cases e <;> simp [FreeEvent.ok]
        rw [show kE P g b Q.sites e = 0 from if_neg this, zero_mul]
      rw [this, inner_zero_right, zero_mul]
    · unfold bE; rw [v0]
      simp only [mul_zero, neg_zero, zero_mul, zero_add, add_zero]; positivity
  obtain ⟨h1, h2⟩ := hL
  have l1 : (1:ℝ) ≤ Q.L1 := by exact_mod_cast h1
  have l2 : (1:ℝ) ≤ Q.L2 := by exact_mod_cast h2
  have F := gen_form (R := Q.sites) (P := P) hg hb (eQ_nb Q) (H2_pb (eQ Q) (H _ _ h1 h2 (b 2 / P.τ) P.ν))
  refine ⟨_, F, ?_⟩
  have tie := hP.tie _ _ h1 h2
  have τe := hP.tau
  rw [card_sites]
  unfold Kb bE
  set N : ℝ := (Q.L1 : ℝ) * Q.L2 with hN
  have N0 : 0 ≤ N := by positivity
  have vN : Q.vol = N * Q.len := rfl
  rw [vN]; subst τe
  set m := FHG.minE (Hr (oS Q.L1 Q.L2))
  have B0 := sq_nonneg (n3 b)
  have bb : b 2 ^ 2 ≤ n3 b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_n3 b 2) 2
  have k1 : P.τ * ((b 2 / P.τ) ^ 2 * N / (2 * c)) ≤ 1 / (2 * c * P.τ) * n3 b ^ 2 * N := by
    have : P.τ * ((b 2 / P.τ) ^ 2 * N / (2 * c)) = 1 / (2 * c * P.τ) * b 2 ^ 2 * N := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bb (by positivity)) N0
  have k2 : P.τ * (|b 2 / P.τ| * |P.ν - 1| * N) ≤ (1 / 2 * n3 b ^ 2 + cμ / 2 * P.ε₀) * N := by
    have : P.τ * (|b 2 / P.τ| * |P.ν - 1| * N) = |b 2| * |P.ν - 1| * N := by rw [abs_div, abs_of_pos hτ]; field_simp
    rw [this]; refine mul_le_mul_of_nonneg_right ?_ N0
    have := hP.nu
    nlinarith [sq_nonneg (|b 2| - |P.ν - 1|), sq_abs (b 2)]
  have k3 : P.τ * (b 2 / P.τ * P.ν * N) = b 2 * P.ν * N := by field_simp
  have k4 : 2 * P.τ * |P.μ| * N ≤ 2 * P.τ * cμ * P.ε₀ * N := by
    refine mul_le_mul_of_nonneg_right ?_ N0
    have := mul_le_mul_of_nonneg_left hP.mu (show 0 ≤ 2 * P.τ by positivity); linarith
  have k5 : 2 * P.τ * (C + 3 * (Q.L1 + Q.L2)) ≤ 2 * P.τ * (C + 3) * (Q.L1 + Q.L2) := by
    have : C + 3 * ((Q.L1 : ℝ) + Q.L2) ≤ (C + 3) * (Q.L1 + Q.L2) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * P.τ by positivity); linarith
  have r2 := Real.sqrt_nonneg 2
  have x1 : 0 ≤ (cμ / 2 + cp + 2 * P.τ * cμ) * g * N := by positivity
  have x2 : 0 ≤ (16 * Real.sqrt 2 * P.τ + 2 * P.τ * (C + 3)) * P.ε₀ * N := by positivity
  have x3 : 0 ≤ 2 * P.τ * (C + 3) * g * N := by positivity
  have x4 : 0 ≤ (cμ / 2 + cp + 2 * P.τ * cμ + 16 * Real.sqrt 2 * P.τ) * (Q.L1 + Q.L2) := by positivity
  have main : -(b 2 * P.ν * N) + (P.τ * (-(2 * m) + (b 2 / P.τ) ^ 2 * N / (2 * c) + b 2 / P.τ * P.ν * N + |b 2 / P.τ| * |P.ν - 1| * N + 2 * (C + 3 * (Q.L1 + Q.L2))) +
      2 * P.τ * |P.μ| * N + 16 * Real.sqrt 2 * g * P.τ * N + 16 * P.τ * n3 b ^ 2 * N) ≤
      P.p * N + (16 * P.τ + 1 / (2 * c * P.τ) + 1 / 2) * n3 b ^ 2 * N + (cμ / 2 + cp + 2 * P.τ * cμ + 16 * Real.sqrt 2 * P.τ + 2 * P.τ * (C + 3)) * (P.ε₀ + g) * N +
        (cμ / 2 + cp + 2 * P.τ * cμ + 16 * Real.sqrt 2 * P.τ + 2 * P.τ * (C + 3)) * (Q.L1 + Q.L2) := by
    linarith
  have := mul_le_mul_of_nonneg_right main ln.le
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · rw [hN]; ring
  · ring
/-- **(F8)**, no graph: any potential functional bounded above by `K`, any prescribed actions in the box -/
theorem F8_K {τ : ℝ} (hτ : 0 < τ) : ∃ Cb > 0, ∀ cμ cp : ℝ, 0 ≤ cμ → 0 ≤ cp → ∃ C0 > 0, ∀ P : Params, POk P τ cμ cp → ∀ g, 0 ≤ g → ∀ (b : Fin 3 → ℝ) (Q : Box), n3 b ≤ 1 →
    ∀ (Ψ : History → ℝ) (K : ℝ) (pres : List Timed), (∀ q ∈ pres, (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1) → (∀ h, Ψ h ≤ K) →
      (∀ w w', kernel P g b Ψ Q w w' pres ≤ er (Real.exp (K + bE P Cb C0 g b Q))) ∧
      -- (F8')
      ∃ L : Eu (XR Q.sites) →L[ℝ] Eu (XR Q.sites), ‖L‖ ≤ Real.exp (K + bE P Cb C0 g b Q) ∧ ∀ w w', kernel P g b Ψ Q w w' pres ≤ er (L (dl w') (rsw Q.sites w)) := by
  obtain ⟨Cb, hCb, H⟩ := gen_box hτ
  refine ⟨Cb, hCb, fun cμ cp h1 h2 => ?_⟩
  obtain ⟨C0, hC0, H⟩ := H cμ cp h1 h2
  refine ⟨C0, hC0, fun P hP g hg b Q hb Ψ K pres hp hK => ?_⟩
  obtain ⟨Λ, F, hΛ⟩ := H P hP g hg b Q hb
  have le : K - b 2 * (P.ν * Q.vol) + Λ * Q.len ≤ K + bE P Cb C0 g b Q := by linarith
  refine ⟨fun w w' => (kernel_le hg hp (fun n ts ev _ _ => hK _) F).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 le)), ?_⟩
  obtain ⟨L, hL, h⟩ := kernel_mat hg hp (fun w n ts ev _ _ => hK _) F
  exact ⟨L, hL.trans (Real.exp_le_exp.2 le), h⟩
/-! ## Graph and flags -/
theorem prob_le (rk : FHG.RankRule) (P : Params) (H : ℝ≥0∞) (F : FHG.Flag) (h : FHG.MHist) : FHG.Flag.prob rk P H F h ≤ 1 := by
  unfold FHG.Flag.prob FHG.Flag.probR; dsimp only
  cases F.mode <;> dsimp only
  · split_ifs <;> simp
  · exact pow_le_one₀ (zero_le _) tsub_le_self
  · split_ifs
    · exact le_rfl
    · exact pow_le_one₀ (zero_le _) tsub_le_self
theorem kernelF_1 {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed} {f : FHG.FreeList → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : FHG.kernelF P g b Ψ Q w w' pres f ≤ kernel P g b Ψ Q w w' pres := by
  unfold FHG.kernelF kernel
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => (mul_le_mul_left' (hf _) _).trans (mul_one _).le
/-- the tilt of the edges is at most `24|b|` per full edge -/
theorem edge_n3 {Q : Box} {G : FHG.Graph} (hG : FHG.GraphOk Q G) (b : Fin 3 → ℝ) : FHG.edgeX Q 1 G (fun _ => b) ≤ 24 * n3 b * FHG.nFull Q G := by
  classical
  have hη : (η : ℝ) = 1 / 200 := rfl
  unfold FHG.edgeX FHG.nFull
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : FHG.Full Q G e
  swap
  · simp [he]
  simp only [he, if_true, mul_one]
  obtain ⟨e1, e2, e3, e4⟩ := hG.ends e
  rw [hη] at e3 e4
  have hn : |((G.edge e).ne : ℝ)| ≤ 1 := by rcases hG.lab e with h | h | h <;> rw [h] <;> norm_num
  have kd : |(((G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1 : ℤ) : ℝ)| ≤ 1 ∧ |(((G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2 : ℤ) : ℝ)| ≤ 1 ∧
      |(G.edge e).hd₀.2 - (G.edge e).tl₀.2| ≤ 1 := by
    rw [e1, e2]
    rcases hG.kind e with ⟨h1, h2, -⟩ | ⟨h1, j, h2⟩ | ⟨h1, h2⟩
    · unfold adjacent at h1
      refine ⟨by rw [← Int.cast_abs]; exact_mod_cast (abs_le.2 (by constructor <;> omega) : |_| ≤ (1:ℤ)), by rw [← Int.cast_abs]; exact_mod_cast (abs_le.2 (by constructor <;> omega) : |_| ≤ (1:ℤ)), by rw [h2]; simp⟩
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      rcases h2 with ⟨a, c⟩ | ⟨a, c⟩ <;> rw [a, c] <;> norm_num
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      rw [abs_le]
      rcases h2 with (h | h) | (h | h) <;> rw [h]
      · constructor <;> linarith [Int.floor_le (G.edge e).hd₀.2, Int.lt_floor_add_one (G.edge e).hd₀.2]
      · constructor <;> linarith [Int.le_ceil (G.edge e).hd₀.2, Int.ceil_lt_add_one (G.edge e).hd₀.2]
      · constructor <;> linarith [Int.floor_le (G.edge e).tl₀.2, Int.lt_floor_add_one (G.edge e).tl₀.2]
      · constructor <;> linarith [Int.le_ceil (G.edge e).tl₀.2, Int.ceil_lt_add_one (G.edge e).tl₀.2]
  obtain ⟨k1, k2, k3⟩ := kd
  have tt : |(G.node (G.edge e).hd).time - (G.node (G.edge e).tl).time| ≤ 5 := by
    rw [abs_le] at *; constructor <;> linarith
  have nb := n3_nonneg b
  have b0 := abs_le_n3 b 0; have b1 := abs_le_n3 b 1; have b2 := abs_le_n3 b 2
  have p0 := mul_le_mul k1 b0 (abs_nonneg _) zero_le_one
  have p1 := mul_le_mul k2 b1 (abs_nonneg _) zero_le_one
  have p2 := mul_le_mul tt b2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at p0 p1 p2
  push_cast at p0 p1
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul hn ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p0 p1)) p2)) (abs_nonneg _) zero_le_one).trans ?_
  change _ ≤ 24 * FH.B.n3 b
  linarith
/-- the wall record lies in the box; nothing else is asked of it -/
def InBox (Q : Box) (lam : Record) : Prop := ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 ≤ a.t ∧ a.t ≤ Q.t1
/-- sum of the rewards of the flags -/
def rew (Fl : List FHG.Flag) : ℝ := (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum
/-- **(F8)** for the graph kernel with flags, and for the unmarked filling. The rewards of the flags, `e^{∑ϱ r^{3/2}}`, are part of the weight (B8) and are shown; (F8) in the text does not show them -/
theorem F8 [FHGR.U.Item3] {τ : ℝ} (hτ : 0 < τ) : ∃ Cb > 0, ∀ cμ cp : ℝ, 0 ≤ cμ → 0 ≤ cp → ∃ C0 > 0, ∀ P : Params, POk P τ cμ cp → ∀ g, 0 ≤ g → ∀ (b : Fin 3 → ℝ) (Q : Box), n3 b ≤ 1 → 1 ≤ Q.len →
    ∀ (Φ : FHG.MPot), FHGR.U.PotOkM P.ε₀ Φ → ∀ (ext : FHG.ExtM) (lam : Record), InBox Q lam →
      (∀ f : FHG.FreeList → ℝ≥0∞, (∀ x, f x ≤ 1) → FHG.ZoF P g b Φ ext Q lam f ≤ er (Real.exp (bE P Cb C0 g b Q))) ∧
      ∀ (rk : FHG.RankRule) (G : FHG.Graph) (H : ℝ≥0∞) (Fl : List FHG.Flag) (f : FHG.FreeList → ℝ≥0∞), g ≤ 1 → FHG.GraphOk Q G → (∀ i, 0 ≤ (G.edge i).charge) → (∀ x, f x ≤ 1) →
        FHG.Zw rk P g b Φ ext Q lam G H Fl f ≤ er (Real.exp (bE P Cb C0 g b Q + 24 * n3 b * FHG.nFull Q G + rew Fl)) := by
  classical
  obtain ⟨Cb, hCb, H⟩ := F8_K hτ
  refine ⟨Cb, hCb, fun cμ cp h1 h2 => ?_⟩
  obtain ⟨C0, hC0, H⟩ := H cμ cp h1 h2
  refine ⟨C0 + 3, by linarith, fun P hP g hg b Q hb hl Φ hΦ ext lam hlam => ?_⟩
  have e0 := hP.e0
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have K : ∀ m h, FHG.PhiOnM Φ Q ext m h ≤ P.ε₀ * (3 * Q.vol) := fun m h => (le_abs_self _).trans (FH.HX.Ex.phi_bdG hΦ e0 hl ext m h)
  have up : P.ε₀ * (3 * Q.vol) + bE P Cb C0 g b Q ≤ bE P Cb (C0 + 3) g b Q := by
    unfold bE
    have a : 0 ≤ 3 * g * Q.vol := by positivity
    have c : 0 ≤ 3 * (((Q.L1 : ℝ) + Q.L2) * Q.len) := by have := Q.hlen; positivity
    linarith
  constructor
  · intro f hf
    refine (kernelF_1 hf).trans (((H P hP g hg b Q hb _ _ lam.timed (fun q hq => ?_) (K [])).1 _ _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 up)))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a1, a2, a3⟩ := hlam a ha
    exact ⟨fun u hu => by rw [List.mem_singleton.1 hu]; exact a1, a2, a3⟩
  · intro rk G Hp Fl f g1 hG hch hf
    have pr : ∀ x, (Fl.map fun F => FHG.Flag.prob rk P Hp F ⟨Q, lam, G, x, false⟩).prod * f x ≤ 1 := fun x => by
      refine mul_le_one' ?_ (hf x)
      clear hf
      induction Fl with
      | nil => simp
      | cons F Fl ih => rw [List.map_cons, List.prod_cons]; exact mul_le_one' (prob_le _ _ _ _ _) ih
    have k := (H P hP g hg b Q hb _ _ (FHG.presG Q lam G) (fun q hq => ?_) (K G.marks)).1 lam.wlo lam.whi
    swap
    · unfold FHG.presG at hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
        obtain ⟨a1, a2, a3⟩ := hlam a (List.mem_filter.1 ha).1
        exact ⟨fun u hu => by rw [List.mem_singleton.1 hu]; exact a1, a2, a3⟩
      · obtain ⟨v, hv, hq⟩ := List.mem_filterMap.1 hq
        have hv := of_decide_eq_true (List.mem_filter.1 hv).2
        unfold FHG.Node.In at hv
        cases hn : G.node v with
        | station x j => rw [hn] at hq; simp [FHG.Node.timed?] at hq
        | phys x u a a' s b' =>
          rw [hn] at hq hv; simp only [FHG.Node.timed?, Option.some.injEq] at hq
          subst hq
          exact ⟨fun u hu => by rw [List.mem_singleton.1 hu]; exact hv.1, hv.2.1.le, hv.2.2.le⟩
    unfold FHG.Zw FHG.ZG
    have ch : 0 ≤ ∑ e, if FHG.Full Q G e then (G.edge e).charge else 0 := Finset.sum_nonneg fun e _ => by split_ifs; exacts [hch e, le_rfl]
    have gn : g ^ FHG.nSrc Q G ≤ 1 := pow_le_one₀ hg g1
    calc _ ≤ er (Real.exp (rew Fl)) * (er (Real.exp (24 * n3 b * FHG.nFull Q G)) * er (Real.exp (P.ε₀ * (3 * Q.vol) + bE P Cb C0 g b Q))) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ((kernelF_1 pr).trans k))
          · unfold rew; linarith
          · refine (mul_le_mul gn (Real.exp_le_exp.2 (edge_n3 hG b)) (Real.exp_pos _).le zero_le_one).trans (one_mul _).le
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
/-! ## The field `f8` -/
/-- **`f8` of `In16`** under what its state must satisfy: the potential is a prefix read without markers (the field `pot`), and `p ≥ p_* - c_p ε₀` -/
theorem f8_of [FHGR.U.Item3] {P₀ : Params} : ∃ Cb₀ > 0, ∀ (c : DConst) (Ok : State → ℝ → Prop) (cp : ℝ), 0 ≤ c.cμ → 0 ≤ cp → (∀ S D, StateOk P₀ c S → Ok S D → ∃ Φ, KQ.Sup S Φ) → (∀ S D, StateOk P₀ c S → Ok S D → PTie S.P cp) →
    ∀ Cb, Cb₀ ≤ Cb → KQ.F8c P₀ c Ok Cb := by
  obtain ⟨Cb₀, h0, H⟩ := F8 P₀.hτ
  refine ⟨Cb₀, h0, fun c Ok cp hc hcp pot tie Cb hCb => ?_⟩
  obtain ⟨C0, hC0, H⟩ := H c.cμ cp hc hcp
  refine ⟨C0 * (258 * 129), fun S D hS hO Q lam b hQ hs1 hsD hU hb => ?_⟩
  obtain ⟨Φ, hΦ⟩ := pot S D hS hO
  obtain ⟨q1, q2, q3, q4⟩ := hQ
  have h := (H S.P ⟨hS.same.τ, hS.eps, hS.mu, hS.nu, tie S D hS hO⟩ 0 le_rfl b Q hb (by rw [q4]; exact hs1) Φ hΦ.2 .open_ lam fun a ha => ⟨(hU a ha).2.1, (hU a ha).2.2.1.le, (hU a ha).2.2.2.1.le⟩).1 (fun _ => 1) fun _ => le_rfl
  rw [KQ.zfree_zo hΦ]
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  unfold bE
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have e0 := hS.eps
  have a1 : Cb₀ * n3 b ^ 2 * Q.vol ≤ Cb * n3 b ^ 2 * Q.vol := by gcongr
  have b0 : (b₀ : ℝ) / 2 = 128 := by norm_num [b₀]
  rw [b0] at q3
  have L : (Q.L1 : ℝ) ≤ 129 * Q.s := by have := (abs_le.1 q3).2; linarith
  have a2 : ((Q.L1 : ℝ) + Q.L2) * Q.len ≤ 258 * Q.s ^ 2 := by rw [← q2, q4]; nlinarith
  have a3 := mul_le_mul_of_nonneg_left a2 hC0.le
  have a4 : 0 ≤ C0 * Q.s ^ 2 := by positivity
  have a5 : 0 ≤ C0 * (S.P.ε₀ * Q.vol) := by positivity
  nlinarith
end FH.F4
#print axioms FH.F4.F8_K
#print axioms FH.F4.F8
#print axioms FH.F4.f8_of
