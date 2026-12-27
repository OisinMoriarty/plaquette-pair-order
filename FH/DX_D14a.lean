/-
FH.DX_D14a: the construction in the proof of Theorem D.14 (lines 3366-3390) for a localised test box: named cores, and the
bound for one box with the coefficient of `L` made small, in the order of choice of the text:
`H_v`; `M₀`, directions, `C_H`; `η`; `j_max` (D.15); `J` (mesh `M_g = 2^J`); `k₀`; records and their thresholds; `s`.
-/
import FH.DX_Mesh
import FH.DX_OpA2
import FH.D_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- the field of Lemma D.15 with a choice `κ` of the constant value on each pure cube -/
structure FieldOk (g : Face → ℝ) {n : ℕ} (w : Fin n → V3_D) (Hb : ℝ) (jmax : ℕ) (U : V3_D → V3_D)
    (pure exc : Finset (ℕ × ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ × ℕ → Fin n) : Prop where
  l2 : L2 U
  normal : IsNormal U (fun T => g T.f / 4 ^ T.j)
  bd : ∀ x, Real.sqrt (V3_D.sq (U x)) ≤ Hb
  idx : ∀ q ∈ pure ∪ exc, q.1 ≤ jmax ∧ q.2.1 < 2 ^ q.1 ∧ q.2.2.1 < 2 ^ q.1 ∧ q.2.2.2 < 2 ^ q.1
  part : ∀ x ∈ cube, ∃! q, q ∈ pure ∪ exc ∧ x ∈ dyCube q
  disj : Disjoint pure exc
  val : ∀ q ∈ pure, ∀ x ∈ dyCube q, U x = w (κ q)
  bdy : ∀ q ∈ pure ∪ exc, (∃ i : Fin 3, (![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i = 0 ∨
    (![q.2.1, q.2.2.1, q.2.2.2] : Fin 3 → ℕ) i = 2 ^ q.1 - 1) → q ∈ exc

/-- the six actual mean normals of the box divided by `a` (line 3373) -/
def meanNorm (P : Params) (a : ℝ) (Q : Box) (lam : Record) (f : Face) : ℝ := flux P Q lam ⟨f, 0, 0, 0⟩ / (a * Q.s ^ 2)

/-- **Core_fill14**. "Assign to every face of the fine mesh the integral of `aU` times `s²`, replace the totals on `∂W` by the
actual ones, round (D.6) and solve parity. Erase the internal assignments inside each pure cube", with D.13.1, D.13.4, D.13.5 and
"Gluing". `C₇` is absolute; `J` and then `k₀ ≥ 2c_P(2^J+1)+4𝖡+4c_P` before `C_m, E_g`. For every phase outside a set of measure
`½c_P`, the box is filled by cubes `V q` of `2^{J-j}` mesh cells: pure ones on the common mesh with ports for Operation B, exceptional
ones in the class with inherited data. ORDER: the excluded set `Θb` is chosen before the vectors `w` and the field, because the
velocities come with the records and so with the phase (D.13.3); D.13.5 allows this if the time planes of ALL dyadic cubes of mesh
cells are avoided, not only those of the cubes of the field. No lower bound of a kernel is asserted. -/
def Core_fill14 (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C₇ ≥ 0, ∀ (gb Hb : ℝ) (jmax J : ℕ), jmax + 2 ≤ J → ∀ k,
  2 * c.cP * ((2 : ℝ) ^ J + 1) + 4 * P₀.B + 4 * c.cP ≤ k → ∃ Cm Eg : ℝ, 0 ≤ Cm ∧ 0 ≤ Eg ∧ ∀ ω > 0, ∃ s₀ : ℝ,
  ∀ (S : State), SOk P₀ (c.kk k) S → ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (ext : Ext), Near (c.kk k) Q → s₀ ≤ Q.s →
  ext.ok Q lam → Regular Pal S.P Q lam v → let a := Q.s ^ (-(γp S.P))
  (∀ f, |meanNorm S.P a Q lam f| ≤ gb) → ∀ qP : ℕ, CPis c qP → ∀ m : ℕ, (b₀ * qP) ∣ m → |(m : ℝ) - Q.s / 2 ^ J| ≤ c.cP / 2 →
    ∃ Θb : Set ℝ, volume Θb ≤ ENNReal.ofReal (c.cP / 2) ∧ ∀ θ ∈ Set.Ico 0 c.cP \ Θb,
      ∀ (n : ℕ) (w : Fin n → V3_D) (U : V3_D → V3_D) (pure exc : Finset (ℕ × ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ × ℕ → Fin n),
      (∀ i, Real.sqrt (V3_D.sq (w i)) ≤ Hb) → FieldOk (meanNorm S.P a Q lam) w Hb jmax U pure exc κ →
      ∃ (N : ℕ) (Sl : Set (Fin N → ℝ)) (V : ℕ × ℕ × ℕ × ℕ → Box) (rV : ℕ × ℕ × ℕ × ℕ → (Fin N → ℝ) → Record), Sl.Nonempty ∧
        ∑ q ∈ pure ∪ exc, (V q).vol = Q.vol ∧ (∀ q ∈ pure ∪ exc, (V q).s = 2 ^ (J - q.1) * m) ∧
        (∀ q ∈ pure, (V q).OnLattice ∧ (V q).L1 = 2 ^ (J - q.1) * m ∧ (V q).L2 = 2 ^ (J - q.1) * m ∧
          (V q).len = 2 ^ (J - q.1) * m ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x1 - Q.ph.o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x2 - Q.ph.o.2 ∧
          (∃ i : ℤ, (V q).t0 = θ + i * c.cP) ∧ ∀ t ∈ Sl, PortsB Pal S.P a ω (J - q.1) (w (κ q)) (V q) (rV q t)) ∧
        (∀ q ∈ exc, Near (c.kk k) (V q) ∧ ∀ t ∈ Sl, InhPorts S.P Cm (C₇ * Hb * a) (V q) (rV q t)) ∧
        ∀ x : ℕ × ℕ × ℕ × ℕ → ℝ, (∀ t ∈ Sl, ∀ q ∈ pure ∪ exc, ∀ e, Ext.ok (V q) (rV q t) e →
            lower (x q) (Zfree S 0 e (V q) (rV q t))) →
          lower (∑ q ∈ pure ∪ exc, x q - Eg * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam)

/-- the mean normals have sum zero and are bounded for localised data (line 3373: "bounded by `ḡ ≤ C`") -/
theorem meanNorm_ok {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ} (h : Regular Pal P Q lam v) {a C : ℝ} (ha : 0 < a)
    (hs : 1 ≤ Q.s) (has : 1 ≤ a * Q.s ^ 2) (hv : ∀ f, |v f| ≤ C * a) :
    ∑ f, meanNorm P a Q lam f = 0 ∧ ∀ f, |meanNorm P a Q lam f| ≤ C + 4 := by
  have hadd : lam.added = [] := by
    unfold Record.added; rw [List.filter_eq_nil_iff]; intro b hb; rw [h.half b hb]; simp
  have h1 := net_eq_sum_flux (P := P) h.wf hadd
  have hT : ∀ f, (⟨f, 0, 0, 0⟩ : Tile) ∈ tilesAt 0 := fun f => mem_tilesAt_D.2 ⟨rfl, by simp, by simp⟩
  have e : ∑ T ∈ tilesAt 0, flux P Q lam T = ∑ f : Face, flux P Q lam ⟨f, 0, 0, 0⟩ := by
    symm
    refine Finset.sum_bij (fun f _ => (⟨f, 0, 0, 0⟩ : Tile)) (fun f _ => hT f) (fun f _ g _ hfg => by simpa using hfg)
      (fun T hT' => ?_) fun _ _ => rfl
    obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT'
    refine ⟨T.f, Finset.mem_univ _, ?_⟩
    obtain ⟨f, j, k1, k2⟩ := T
    simp only [pow_zero, Nat.lt_one_iff] at h1 h2 h3
    simp [h1, h2, h3]
  constructor
  · unfold meanNorm
    rw [← Finset.sum_div, ← e, h1, h.net]; simp
  · intro f
    have h2 := (h.face f).r1 ⟨f, 0, 0, 0⟩ (Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT f⟩) rfl
    have h3 := hv f
    unfold meanNorm
    have hp : 0 < a * Q.s ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have e2 : (⟨f, 0, 0, 0⟩ : Tile).width Q = Q.s := by simp [Tile.width]
    rw [e2] at h2
    calc _ = |(flux P Q lam ⟨f, 0, 0, 0⟩ - v f * Q.s ^ 2) + v f * Q.s ^ 2| := by ring_nf
      _ ≤ 4 + |v f| * Q.s ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg Q.s)]; linarith
      _ ≤ 4 * (a * Q.s ^ 2) + C * a * Q.s ^ 2 := by gcongr; linarith
      _ = _ := by ring

/-- accounting for one exceptional cube, (D12) at amplitude `a = s^{-γ'}`, `T₀ = s^{2+ρ} = a²s³` -/
theorem exc_cost {P : Params} (hσ : 0 < P.σ) (hσ1 : 20 * P.σ ≤ 1) {CA C'' O L α s V l a : ℝ} (hCA : 0 ≤ CA) (hC : 0 ≤ C'')
    (hO : 0 ≤ O) (hL : 0 ≤ L) (hs : 1 ≤ s) (hl0 : 0 < l) (hl : l ≤ 1) (hV1 : 1 ≤ V) (hV : V ≤ 2 * l * s) (hVs : V ≤ s)
    (haT : a ^ 2 * s ^ 3 = s ^ (2 + 20 * P.σ)) :
    errA P CA C'' O L (α * a) V ≤ L * (CA * (8 * (α ^ 2 + 1))) * (l ^ (2 + 20 * P.σ) * s ^ (2 + 20 * P.σ)) +
      L * (CA * C'') * s ^ 2 + O * (s ^ 2 * (1 + Real.log s) ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hV0 : 0 < V := by linarith
  set T₀ := s ^ (2 + 20 * P.σ) with hT₀
  have hT0 : 0 < T₀ := by positivity
  set le := l ^ (2 + 20 * P.σ) with hle
  have hl3 : l ^ 3 ≤ le := by
    rw [hle, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hl0 hl (by push_cast; linarith)
  have h1 : (α * a) ^ 2 * V ^ 3 ≤ α ^ 2 * (8 * (le * T₀)) := by
    calc (α * a) ^ 2 * V ^ 3 ≤ (α * a) ^ 2 * (2 * l * s) ^ 3 := by gcongr
      _ = α ^ 2 * (8 * (l ^ 3 * (a ^ 2 * s ^ 3))) := by ring
      _ ≤ _ := by rw [haT]; gcongr
  have h2 : V ^ (2 + 20 * P.σ) ≤ 8 * (le * T₀) := by
    calc V ^ (2 + 20 * P.σ) ≤ (2 * l * s) ^ (2 + 20 * P.σ) := Real.rpow_le_rpow hV0.le hV (by linarith)
      _ = 2 ^ (2 + 20 * P.σ) * (le * T₀) := by
          rw [Real.mul_rpow (by positivity) hs0.le, Real.mul_rpow (by norm_num) hl0.le]; ring
      _ ≤ 2 ^ (3 : ℝ) * (le * T₀) := by gcongr <;> linarith
      _ = _ := by norm_num
  have h3 : V ^ 2 ≤ s ^ 2 := by gcongr
  have h4 : V ^ 2 * (1 + Real.log V) ^ 2 ≤ s ^ 2 * (1 + Real.log s) ^ 2 := by
    have := Real.log_nonneg hV1
    have := Real.log_le_log hV0 hVs
    gcongr
  unfold errA
  calc _ ≤ CA * L * (α ^ 2 * (8 * (le * T₀)) + 8 * (le * T₀) + C'' * s ^ 2) + O * (s ^ 2 * (1 + Real.log s) ^ 2) := by gcongr
    _ = _ := by ring

/-- accounting for one pure cube, (D13): the coefficient of `L` is `O(M_g^{-ρ})`, whatever `n` -/
theorem pure_cost {P : Params} (hσ : 0 < P.σ) (hσ1 : 20 * P.σ ≤ 1) {CB L s a : ℝ} {J n m : ℕ} (hCB : 0 ≤ CB) (hL : 0 ≤ L)
    (hs : 1 ≤ s) (hm : 0 < m) (hms : (m : ℝ) ≤ 2 * (s / 2 ^ J)) (hn : 1 ≤ n) (hV : (n : ℝ) * m ≤ s)
    (haT : a ^ 2 * s ^ 3 = s ^ (2 + 20 * P.σ)) :
    errB P CB L a 1 n m ≤ (CB + 2) * s ^ (2 + 20 * P.σ) + L * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) * s ^ (2 + 20 * P.σ) := by
  have hs0 : 0 < s := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ρ := 20 * P.σ with hρ
  set T₀ := s ^ (2 + ρ) with hT₀
  have hT0 : 0 < T₀ := by positivity
  set h : ℝ := (1 / 2 : ℝ) ^ (ρ * J) with hh
  have e0 : ((1 : ℝ) / 2) ^ (ρ * J) = (1 / 2 ^ J) ^ ρ := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, one_div_pow]
  have hh1 : 1 / 2 ^ J ≤ h := by
    rw [hh, e0]
    have : (1 : ℝ) / 2 ^ J ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    calc (1 : ℝ) / 2 ^ J = (1 / 2 ^ J) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) this hσ1
  have hx1 : (n : ℝ) ^ 3 * (a ^ 2 * (m : ℝ) ^ 3) ≤ T₀ := by
    calc _ = a ^ 2 * ((n : ℝ) * m) ^ 3 := by ring
      _ ≤ a ^ 2 * s ^ 3 := by gcongr
      _ = _ := haT
  have hx2 : (n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) ≤ 2 * h * T₀ := by
    calc _ = a ^ 2 * (((n : ℝ) * m) ^ 2 * m) := by ring
      _ ≤ a ^ 2 * (s ^ 2 * (2 * (s / 2 ^ J))) := by gcongr
      _ = 2 * (1 / 2 ^ J) * (a ^ 2 * s ^ 3) := by field_simp
      _ ≤ _ := by rw [haT]; gcongr
  have hx3 : (n : ℝ) ^ 2 * (m : ℝ) ^ (2 + ρ) ≤ 2 * h * T₀ := by
    have e1 : (m : ℝ) ^ (2 + ρ) = m ^ 2 * (m : ℝ) ^ ρ := by rw [Real.rpow_add hm0]; norm_num
    have e2 : T₀ = s ^ 2 * s ^ ρ := by rw [hT₀, Real.rpow_add hs0]; norm_num
    have e3 : (m : ℝ) ^ ρ ≤ 2 * (s ^ ρ * h) := by
      calc (m : ℝ) ^ ρ ≤ (2 * (s * (1 / 2 ^ J))) ^ ρ := Real.rpow_le_rpow hm0.le (by rw [mul_one_div]; exact hms) (by linarith)
        _ = 2 ^ ρ * (s ^ ρ * h) := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hs0.le (by positivity), hh, e0]
        _ ≤ 2 ^ (1 : ℝ) * (s ^ ρ * h) := by gcongr; norm_num
        _ = _ := by rw [Real.rpow_one]
    rw [e1, e2]
    calc _ = ((n : ℝ) * m) ^ 2 * (m : ℝ) ^ ρ := by ring
      _ ≤ s ^ 2 * (2 * (s ^ ρ * h)) := by gcongr
      _ = _ := by ring
  have hx4 : (n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) ≤ T₀ := by
    refine le_trans ?_ hx1
    have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
    gcongr
  unfold errB
  simp only
  have k1 := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ CB + 1 by linarith)
  have k2 := mul_le_mul_of_nonneg_left (add_le_add hx2 hx3) (mul_nonneg hCB hL)
  have e : (n : ℝ) ^ 3 * (CB * (a ^ 2 * (m : ℝ) ^ 3) + 1 * (a ^ 2 * (m : ℝ) ^ 3)) +
      CB * L * ((n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + ρ))) + 1 * ((n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)) =
      (CB + 1) * ((n : ℝ) ^ 3 * (a ^ 2 * (m : ℝ) ^ 3)) + CB * L * ((n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) +
      (n : ℝ) ^ 2 * (m : ℝ) ^ (2 + ρ)) + (n : ℝ) ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) := by ring
  rw [e]
  nlinarith

set_option maxHeartbeats 1500000 in
/-- adding up the cubes of one localised box -/
theorem sum_fill {P : Params} (hσ : 0 < P.σ) (hσ1 : 20 * P.σ ≤ 1) {CA CB C'' O α L a s pv Eg ηη : ℝ} {J N m : ℕ} (hCA : 0 ≤ CA)
    (hCB : 0 ≤ CB) (hC : 0 ≤ C'') (hO : 0 ≤ O) (hL : 0 ≤ L) (hs : 1 ≤ s) (hm : 1 ≤ m) (hms : (m : ℝ) ≤ 2 * (s / 2 ^ J))
    (hms2 : 2 ^ J * (m : ℝ) ≤ 2 * s) (haT : a ^ 2 * s ^ 3 = s ^ (2 + 20 * P.σ)) (pure exc : Finset (ℕ × ℕ × ℕ × ℕ))
    (hdisj : Disjoint pure exc) (hN : pure.card + exc.card ≤ N) (hq : ∀ q ∈ pure ∪ exc, 1 ≤ q.1 ∧ q.1 ≤ J)
    (hη : ∑ q ∈ exc, ((2 : ℝ) ^ q.1)⁻¹ ^ (2 + 20 * P.σ) ≤ ηη) (vol : ℕ × ℕ × ℕ × ℕ → ℝ) (hvol : ∑ q ∈ pure ∪ exc, vol q = pv)
    (p : ℝ) (c1 : CA * (8 * (α ^ 2 + 1)) * ηη ≤ 1 / 32) (c2 : (N : ℝ) * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) ≤ 1 / 32)
    (c3 : 32 * (N * (CA * C'')) * s ^ 2 ≤ s ^ (2 + 20 * P.σ)) (c4 : N * O * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P.σ))
    (c5 : Eg * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P.σ)) :
    p * pv - (L / 8 + (N * (CB + 2) + 2)) * s ^ (2 + 20 * P.σ) ≤
      ∑ q ∈ pure ∪ exc, (p * vol q - if q ∈ exc then errA P CA C'' O L (α * a) (2 ^ (J - q.1) * m)
        else errB P CB L a 1 (2 ^ (J - q.1)) m) - Eg * (s ^ 2 * (1 + Real.log s) ^ 2) := by
  set T₀ := s ^ (2 + 20 * P.σ) with hT₀
  have hT0 : 0 < T₀ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hside : ∀ q ∈ pure ∪ exc, (2 : ℝ) ^ (J - q.1) * m = ((2 : ℝ) ^ q.1)⁻¹ * (2 ^ J * m) ∧ ((2 : ℝ) ^ q.1)⁻¹ ≤ 1 / 2 := by
    intro q h
    obtain ⟨h1, h2⟩ := hq q h
    constructor
    · have : (2 : ℝ) ^ J = 2 ^ (J - q.1) * 2 ^ q.1 := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    · rw [← one_div]
      have : (2 : ℝ) ≤ 2 ^ q.1 := by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h1
      gcongr
  have he : ∀ q ∈ exc, errA P CA C'' O L (α * a) (2 ^ (J - q.1) * m) ≤
      L * (CA * (8 * (α ^ 2 + 1))) * (((2 : ℝ) ^ q.1)⁻¹ ^ (2 + 20 * P.σ) * T₀) + (L * (CA * C'') * s ^ 2 + O * (s ^ 2 * (1 + Real.log s) ^ 2)) := by
    intro q h
    obtain ⟨h1, h2⟩ := hside q (Finset.mem_union_right _ h)
    have hl0 : (0 : ℝ) < ((2 : ℝ) ^ q.1)⁻¹ := by positivity
    have := exc_cost (P := P) hσ hσ1 hCA hC hO hL hs hl0 (by linarith) (α := α) (V := 2 ^ (J - q.1) * m)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm1)
      (by rw [h1]; nlinarith) (by rw [h1]; nlinarith [mul_nonneg hl0.le (show (0:ℝ) ≤ 2 ^ J * m by positivity)]) haT
    linarith
  have hp : ∀ q ∈ pure, errB P CB L a 1 (2 ^ (J - q.1)) m ≤
      (CB + 2) * T₀ + L * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) * T₀ := by
    intro q h
    obtain ⟨h1, h2⟩ := hside q (Finset.mem_union_left _ h)
    refine pure_cost hσ hσ1 hCB hL hs (by omega) hms Nat.one_le_two_pow ?_ haT
    push_cast; rw [h1]; nlinarith [show (0:ℝ) ≤ 2 ^ J * m by positivity]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hvol, Finset.sum_union hdisj]
  have s1 : ∑ q ∈ pure, (if q ∈ exc then errA P CA C'' O L (α * a) (2 ^ (J - q.1) * m) else errB P CB L a 1 (2 ^ (J - q.1)) m) ≤
      N * ((CB + 2) * T₀ + L * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) * T₀) := by
    refine (Finset.sum_le_card_nsmul _ _ ((CB + 2) * T₀ + L * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) * T₀) fun q h => ?_).trans ?_
    · rw [if_neg (Finset.disjoint_left.1 hdisj h)]; exact hp q h
    · rw [nsmul_eq_mul]
      have : (pure.card : ℝ) ≤ N := by exact_mod_cast (by omega : pure.card ≤ N)
      gcongr
  have s2 : ∑ q ∈ exc, (if q ∈ exc then errA P CA C'' O L (α * a) (2 ^ (J - q.1) * m) else errB P CB L a 1 (2 ^ (J - q.1)) m) ≤
      L * (CA * (8 * (α ^ 2 + 1))) * (ηη * T₀) + N * (L * (CA * C'') * s ^ 2 + O * (s ^ 2 * (1 + Real.log s) ^ 2)) := by
    refine (Finset.sum_le_sum fun q h => (if_pos h).le.trans (he q h)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have : (exc.card : ℝ) ≤ N := by exact_mod_cast (by omega : exc.card ≤ N)
    gcongr
  have d1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg hL hT0.le)
  have d2 := mul_le_mul_of_nonneg_left c2 (mul_nonneg hL hT0.le)
  have d3 := mul_le_mul_of_nonneg_left c3 hL
  have x1 : (N : ℝ) * ((CB + 2) * T₀ + L * (CB * (4 * (1 / 2) ^ (20 * P.σ * J))) * T₀) =
    N * (CB + 2) * T₀ + L * T₀ * (N * (CB * (4 * (1 / 2) ^ (20 * P.σ * J)))) := by ring
  have x2 : L * (CA * (8 * (α ^ 2 + 1))) * (ηη * T₀) + N * (L * (CA * C'') * s ^ 2 + O * (s ^ 2 * (1 + Real.log s) ^ 2)) =
    L * T₀ * (CA * (8 * (α ^ 2 + 1)) * ηη) + L * (32 * (N * (CA * C'')) * s ^ 2) / 32 + N * O * (s ^ 2 * (1 + Real.log s) ^ 2) := by ring
  have x3 : (L / 8 + (N * (CB + 2) + 2)) * T₀ = L * T₀ / 8 + N * (CB + 2) * T₀ + 2 * T₀ := by ring
  have x4 : 0 ≤ L * T₀ := by positivity
  rw [x3]
  rw [x1] at s1
  rw [x2] at s2
  linarith

#print axioms sum_fill
#print axioms meanNorm_ok
#print axioms exc_cost
#print axioms pure_cost
end FH
