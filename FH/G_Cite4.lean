/-
FH.G_Cite4: (G35) from (G34); the density of (G36): uniqueness, invariance under subsequences, convexity and bounds in the limit, a common
subsequence for two families of sides (D.16, D.17, F.21). No axioms, no `sorry`.
-/
import FH.G_Cite3
open Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG
open FH
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- the first half of `G_17` alone -/
def G17a (rk : RankRule) (M : Model) (h : HC) (Cper e2s C Cs : ℝ) (F : Fix3) (s₀ : ℝ) (t : Thr) : Prop :=
  ∀ e, 0 < e → e ≤ 1 / 20 → (C * e) ^ F.ξ ≤ 1 / 2 → ∃ Ce > 0, ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + (Cper + C * e * F.X.C₁) * sq3 b * Q.vol +
      Cs * (1 + F.X.C₂) * e ^ F.σ * Q.s ^ (2 + F.σ) + Ce * Q.s ^ (2 + F.κs) * Real.log (2 * Q.s))

/-- (G35) follows from (G34) with one `e` for all `C₁, C₂` with `C₁ ≥ 8 C_per`, `C₂ ≥ 1` -/
theorem G17_of {h : HC} {Cper e2s : ℝ} (H : ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0, G17a rk M h Cper e2s C Cs F s₀ t) :
    G_17 rk M h Cper e2s := by
  obtain ⟨C, hC, H⟩ := H
  refine ⟨C, hC, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t, Cs, hCs, H⟩ := H F hF hτ s₀
  have s0 : 0 < F.σ := by have := hF.x.g11.1; unfold Fix3.σ; linarith
  have xi : 0 < F.ξ := by have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  have C10 := hF.x.pos.2.2.2.1; have C21 := hF.x.pos.2.2.2.2.1
  refine ⟨t, Cs, hCs, H, fun h8 => ?_⟩
  obtain ⟨e, e0, e1, e2, e3, e4⟩ := Fin.choose_e hC hCs s0 xi
  obtain ⟨Ce, hCe, D0, H⟩ := H e e0 e1 e2
  obtain ⟨D1, h1⟩ := eventually_atTop.1 (Fin.shell (Ce := Ce) (show F.κs < F.σ by unfold Fix3.κs; linarith) (show 0 < F.X.C₂ / 8 by linarith))
  refine ⟨e, e0, e1, max (max D0 D1) 1, fun q L₁ μ m Q lam ext HH Hact b hD hs hi hsub hd hQ hw hb hH hH' => ?_⟩
  have a1 := H q L₁ μ m Q lam ext HH Hact b ((le_max_left _ _).trans ((le_max_left _ _).trans hD)) hs hi hsub hd hQ hw hb hH hH'
  have a2 := h1 Q.s ((le_max_right _ _).trans ((le_max_left _ _).trans hD))
  have s1 : 1 ≤ Q.s := (le_max_right _ _).trans hD
  have v0 : 0 ≤ Q.vol := by have := Q.hlen; unfold Box.vol; positivity
  refine le_trans a1 (EReal.coe_le_coe_iff.2 ?_)
  have b1 : (Cper + C * e * F.X.C₁) * (sq3 b * Q.vol) ≤ F.X.C₁ / 4 * (sq3 b * Q.vol) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) v0)
    linarith [e3 _ C10.le]
  have b2 := mul_le_mul_of_nonneg_right (e4 _ C21) (show 0 ≤ Q.s ^ (2 + F.σ) by positivity)
  linarith

/-! ## the density -/

/-- "(G36) is unchanged" on a further subsequence -/
theorem QLim.sub {c : ℕ → Mem} {qj qq} (h : QLim M F c qj qq) {φ : ℕ → ℕ} (hφ : StrictMono φ) : QLim M F (c ∘ φ) qj qq :=
  ⟨fun j hj z => (h.1 j hj z).comp hφ.tendsto_atTop, h.2⟩

theorem QLim.uniq {c : ℕ → Mem} {qj qj' qq qq'} (h : QLim M F c qj qq) (h' : QLim M F c qj' qq') : (∀ j ≥ 1, qj j = qj' j) ∧ qq = qq' := by
  have a : ∀ j ≥ 1, qj j = qj' j := fun j hj => funext fun z => EReal.coe_injective (tendsto_nhds_unique (h.1 j hj z) (h'.1 j hj z))
  refine ⟨a, funext fun z => tendsto_nhds_unique (h.2 z) ((h'.2 z).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with j hj; rw [a j hj]

/-- D.16/D.17 and F.21: two subsequences of one sequence with a common refinement carry the same `q` -/
theorem QLim.common {c : ℕ → Mem} {φ ψ α β : ℕ → ℕ} {qj qj' qq qq'} (h : QLim M F (c ∘ φ) qj qq) (h' : QLim M F (c ∘ ψ) qj' qq')
    (hα : StrictMono α) (hβ : StrictMono β) (e : φ ∘ α = ψ ∘ β) : qq = qq' := by
  have a := h.sub hα; have b := h'.sub hβ
  rw [Function.comp_assoc] at a b; rw [e] at a
  exact (a.uniq b).2

theorem cvx_lim {f : ℕ → (Fin 3 → ℝ) → ℝ} {g : (Fin 3 → ℝ) → ℝ} (hf : ∀ᶠ n in atTop, Cvx (f n)) (h : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) : Cvx g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (h _) (((h x).const_mul a).add ((h y).const_mul b)) ?_
  filter_upwards [hf] with n hn
  exact hn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- G.18: the statements about `q` follow from those about the `q_j`; the limit in `j` exists because the `q_j` increase and are bounded -/
theorem q_of_qj {qj : ℕ → (Fin 3 → ℝ) → ℝ} {C3 : ℝ} (b : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z)
    (cv : ∀ j ≥ 1, Cvx (qj j)) : ∃ qq, (∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (qq z))) ∧ Cvx qq ∧ (∀ z, 0 ≤ qq z ∧ qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  have mono : ∀ z, Monotone fun j => qj (j + 1) z := fun z => monotone_nat_of_le_succ fun j => (b (j + 1) (by omega) z).2.2
  have bdd : ∀ z, BddAbove (Set.range fun j => qj (j + 1) z) := fun z => ⟨C3 * sq3 z, by rintro _ ⟨j, rfl⟩; exact (b (j + 1) (by omega) z).2.1⟩
  have L : ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (⨆ j, qj (j + 1) z)) := fun z => (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciSup (mono z) (bdd z))
  refine ⟨fun z => ⨆ j, qj (j + 1) z, L, cvx_lim ((eventually_ge_atTop 1).mono cv) L, fun z => ⟨?_, ?_⟩, fun j hj z => ?_⟩
  · exact ge_of_tendsto (L z) ((eventually_ge_atTop 1).mono fun j hj => (b j hj z).1)
  · exact le_of_tendsto (L z) ((eventually_ge_atTop 1).mono fun j hj => (b j hj z).2.1)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact le_ciSup (bdd z) i

/-- G.19 and the box in G.20, last limit: `x_n ≤ (1-ϑ_j) q_j + C ϑ_j + o_j(1)` for every `j`, `ϑ_j → 0` -/
theorem last_j {x : ℕ → ℝ} {qj th : ℕ → ℝ} {qq C : ℝ} (hq : Tendsto qj atTop (𝓝 qq)) (ht : Tendsto th atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ∀ et > 0, ∀ᶠ n in atTop, x n ≤ (1 - th j) * qj j + C * th j + et) : ∀ et > 0, ∀ᶠ n in atTop, x n ≤ qq + et := by
  intro et het
  have l : Tendsto (fun j => (1 - th j) * qj j + C * th j) atTop (𝓝 ((1 - 0) * qq + C * 0)) :=
    ((tendsto_const_nhds.sub ht).mul hq).add (tendsto_const_nhds.mul ht)
  obtain ⟨j, h1, h2⟩ := (h.and (l.eventually (ge_mem_nhds (show (1 - 0) * qq + C * 0 < qq + et / 2 by linarith)))).exists
  filter_upwards [h1 (et / 2) (by linarith)] with n hn
  linarith

end FHG
#print axioms FHG.G17_of
#print axioms FHG.QLim.common
#print axioms FHG.q_of_qj
#print axioms FHG.last_j
