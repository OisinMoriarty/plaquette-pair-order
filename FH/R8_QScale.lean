/-
FH.R8_QScale. A subdivision fits in every exterior block in the comparison.
Its density error is bounded by a constant times a² independent of the
two fixed subdivision indices. The starting size may depend on both.
-/
import FH.R8_QPrice
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U FH.F8
open FHG (Model Fix3)
variable {P : Params} {F : Fix3} {D σ u s a : ℝ}

lemma side_top (j : ℕ) : Tendsto (fun D : ℝ => side D j) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const
    (show 0 < (2:ℝ) ^ (j+1) by positivity))
  filter_upwards [FHGR.DN_low j] with R hr
  rwa [DN_eq] at hr

lemma small_grade (hσ : 0 < σ) (hu : 0 < u) (hs : u ≤ s) (hw : s ≤ 16 * u)
    (hd : s ≤ D) (hc : 16 * D ^ (2 + σ) ≤ a ^ 2 * s ^ 3) : u ^ σ / u ≤ a ^ 2 := by
  have s0 := hu.trans_le hs
  have hD : 0 < D := s0.trans_le hd
  have h1 := Real.rpow_le_rpow hu.le hs hσ.le
  have h2 := Real.rpow_le_rpow s0.le hd (show 0 ≤ 2 + σ by linarith)
  rw [Real.rpow_add s0, Real.rpow_two] at h2
  have hm := mul_le_mul h1 hw s0.le (Real.rpow_nonneg s0.le _)
  apply le_of_mul_le_mul_right _ (show 0 < s ^ 3 by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg s),
    mul_le_mul_of_nonneg_right hc hu.le, mul_le_mul_of_nonneg_right h2 hu.le]

lemma tilt_zero (h : 0 < P.γ) (z : V3_D) :
    Tendsto (fun D : ℝ => n3 (aR P D • z)) atTop (𝓝 0) := by
  have e : (fun D : ℝ => n3 (aR P D • z)) = fun D => |D ^ (-P.γ)| * n3 z := by
    funext D
    unfold n3
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, aR]
    ring
  rw [e]
  simpa using (tendsto_rpow_neg_atTop h).abs.mul_const (n3 z)

lemma select_scale (h : ExpOk P) (z : V3_D) (j : ℕ)
    (hd : side D j ≤ D)
    (big : 4 * (mesh 0 : ℝ) ≤ side D j / 2)
    (low : n3 (aR P D • z) ≤ (mesh 0 : ℝ) ^ (-(P.γ + P.δ)))
    (hc : 16 * D ^ (2 + P.σ) ≤ (aR P D) ^ 2 * (side D j) ^ 3) :
    ∃ i : ℕ, 4*(mesh i : ℝ) ≤ side D j / 2 ∧ n3 (aR P D • z) ≤ DT.rad P (mesh i) ∧
      (mesh i : ℝ)^P.σ / (mesh i : ℝ) ≤ (1 + 4 * n3 z ^ 2) * (aR P D)^2 := by
  obtain ⟨i, -, w, hi, alt⟩ := select_mesh
    (fun s => n3 (aR P D • z) ≤ s ^ (-(P.γ + P.δ))) big low
  have p (k : ℕ) : 0 < mesh k := by exact_mod_cast mesh_pos k
  refine ⟨i, w, by rwa [rad_val h (p _)], ?_⟩
  have t := mesh_pos i
  rcases alt with h1 | h2
  · have h3 := small_grade h.σpos t (by linarith : (mesh i : ℝ) ≤ side D j) (by linarith) hd hc
    exact h3.trans (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
  · have u : DT.rad P (mesh (i+1)) ≤ n3 (aR P D • z) := by
      rw [rad_val h (p _), mesh_succ]
      push_cast
      exact le_of_not_ge h2
    have h3 := rad_lower h (p i) (p (i+1)) (by rw [mesh_succ]; omega) u
    have e : n3 (aR P D • z) ^ 2 = (aR P D)^2 * n3 z ^ 2 := FHGR.sq3_smul _ _
    rw [e, show P.σ - 1 = -1 + P.σ by ring, wt t] at h3
    linarith only [h3, sq_nonneg (aR P D)]

variable {M : Model} {Cp : ℝ} {c : DConst} {m : ℕ → FHGR.Mem}
    {S : ℕ → State} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

lemma Seq.scale (h : Seq M F Cp c m S g q) (hF : F.Ok) (z : V3_D) (j : ℕ) :
    ∀ᶠ n in atTop, ∃ i : ℕ, (mesh i : ℝ) ≤ side (m n).R j / 2 ∧
      (mesh i : ℝ) ≤ (1 - c.cgap) * (m n).R ∧
      n3 (aR (S n).P (m n).R • z) ≤ DT.rad (S n).P (mesh i) ∧
      (mesh i : ℝ)^(S n).P.σ / (mesh i : ℝ) ≤ (1 + 4 * n3 z ^ 2) * (aR (S n).P (m n).R)^2 := by
  have hh := (h.pt 0).ok
  have hg : 0 < F.X.P₀.γ := by rw [← hh.same.γ]; exact hh.exp.θpos.trans hh.exp.θγ
  have h0 := mesh_pos 0
  have h1 : 0 < (mesh 0 : ℝ) ^ (-(F.X.P₀.γ + F.X.P₀.δ)) := by positivity
  filter_upwards [h.top.eventually (FHGR.dom hF j 16 one_pos),
    h.top.eventually ((side_top j).eventually_ge_atTop (8 * mesh 0)),
    h.top.eventually ((tilt_zero hg z).eventually (ge_mem_nhds h1))] with n hn hi hw
  have t := h.pt n
  have hd : 0 ≤ (m n).R := zero_le_one.trans t.hd
  have hs : side (m n).R j ≤ (m n).R := by rw [← DN_eq]; exact FHGR.DN_leR hd j
  have hh : 4 * (mesh 0 : ℝ) ≤ side (m n).R j / 2 := by
    change 8 * (mesh 0 : ℝ) ≤ side (m n).R j at hi
    linarith
  have hl : n3 (aR (S n).P (m n).R • z) ≤
      (mesh 0 : ℝ) ^ (-((S n).P.γ + (S n).P.δ)) := by
    unfold aR Params.δ
    rw [t.ok.same.γ, t.ok.same.σ]
    exact hw
  have hc : 16 * (m n).R ^ (2 + (S n).P.σ) ≤
      (aR (S n).P (m n).R) ^ 2 * side (m n).R j ^ 3 := by
    rw [t.ok.same.σ, t.amp]
    rw [one_mul, DN_eq] at hn
    exact hn
  obtain ⟨i, hw, hb, ha⟩ := select_scale t.ok.exp z j hs hh hl hc
  have pi := mesh_pos i
  exact ⟨i, by linarith, by linarith [mul_le_mul_of_nonneg_right t.ok.d1.gap.2 hd], hb, ha⟩

end FH.R8.Q
#print axioms FH.R8.Q.Seq.scale
