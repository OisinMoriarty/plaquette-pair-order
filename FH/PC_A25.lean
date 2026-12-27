/-
FH.PC_A25: **`Γ_Z < ∞`, i.e. `FH.PB.A25S`** (`A25S_of`), for every `κ`, every `ε > 0`, every even or odd torus with side at least 4. `GamZ_fin`: for any marked system with summable letters (with the factor `e^{c deg}`) `Γ_Z` is finite.
The letters are summable with every such factor, since the scale `ε e^{c}` in (A9) gives the factor `e^{c(deg - 2)}` and (A16) converges at every scale (`A16_all`). No smallness is proved here. No axioms, no `sorry`.
-/
import FH.PB_A7
import FH.BR_C9
open MeasureTheory FH.AR FH.HI FH.PA
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
/-- size of a vertex -/
def ja (Y : Sys S) (c : ℝ) (v : Y.V) : ℝ := (‖Y.m0 v.1 v.2.2 v.2.1‖ + ‖Y.m1 v.1 v.2.2 v.2.1‖) * Real.exp (c * Y.deg v.1)
lemma ja_nn (c : ℝ) (v : Y.V) : 0 ≤ ja Y c v := by unfold ja; positivity
lemma int_bd (f : (S → Option Y.Λ) → ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {β : ℝ}, 0 ≤ β → ∀ ω : Y.Ω, |∫ t in (0:ℝ)..β, f (stt ω t)| ≤ B * β := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun η : S → Option Y.Λ => |f η|).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun {β} hβ ω => ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := β) (C := max B 0) (f := fun t => f (stt ω t)) fun t _ => (hB ⟨_, rfl⟩).trans (le_max_left _ _)
  rwa [sub_zero, abs_of_nonneg hβ, Real.norm_eq_abs] at this
lemma vol_Simp (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : volume (Simp n t) ≤ ENNReal.ofReal (t ^ n / n.factorial) := by
  rcases ht.eq_or_lt with rfl | h0
  · rcases n with _ | n
    · refine (measure_mono (Set.subset_univ _)).trans ?_; simp [volume_pi]
    · have : Simp (n+1) 0 = ∅ := Set.eq_empty_of_forall_notMem fun u hu => absurd ((hu.1 0).1.trans (hu.1 0).2) (lt_irrefl _)
      rw [this]; simp
  have h := FH.DR.simplex_vol { x1 := 0, x2 := 0, L1 := 0, L2 := 0, t0 := 0, len := t, s := 0, ph := ⟨(0,0), true, true, true⟩, hlen := h0 } n
  refine (measure_mono fun u hu => ?_).trans h
  exact ⟨hu.2, fun i => ⟨(hu.1 i).1, by unfold Box.t1; simpa using (hu.1 i).2⟩⟩
lemma dt (ω : Y.Ω) (c : ℝ) : ∏ k, Real.exp (c * Y.deg (ω.1.2.1 k).1) = Real.exp (c * dtot ω) := by
  rw [← Real.exp_sum]; congr 1; unfold dtot; push_cast; rw [Finset.mul_sum]
/-- **`Γ_Z < ∞` for summable letters** -/
theorem GamZ_fin (μ κ Cs τ gt : ℝ) (M : ℕ) (hτ : 0 < τ) (Z : Finset (S × Fin M)) (hs : Summable (ja Y (|κ| * |Cs|))) : GamZ Y μ κ Cs τ gt M Z ≠ ⊤ := by
  classical
  set β : ℝ := M * τ with hβ
  have hb : 0 ≤ β := by positivity
  obtain ⟨B1, b1, h1⟩ := int_bd (Y := Y) fun η => ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)
  obtain ⟨B2, b2, h2⟩ := int_bd (Y := Y) fun η => ∑ x, (η x).elim 0 fun l => Y.en l - μ * Y.q l
  set K : ℝ := Real.exp (|κ| * (|Cs| * (B1 * β / τ) + 1 + Z.card) + |gt| * (B1 * β) / 16 + B2 * β) with hK
  have pt : ∀ ω : Y.Ω, jet μ β ω * AR.tilt κ Cs τ gt M Z ω ≤ K * ∏ k, ja Y (|κ| * |Cs|) (ω.1.2.1 k) := fun ω => by
    have t0 := Tfail_nonneg hb ω
    have t1 : Tfail β ω ≤ B1 * β := (le_abs_self _).trans (h1 hb ω)
    have e : ∏ k, ja Y (|κ| * |Cs|) (ω.1.2.1 k) = (∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖)) * Real.exp (|κ| * |Cs| * dtot ω) := by
      unfold ja; rw [Finset.prod_mul_distrib, dt]
    rw [e]; unfold jet decay AR.tilt kZ; rw [← hβ, hK]
    have p0 : 0 ≤ ∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖) := by positivity
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) p0
    have a1 := neg_abs_le (∫ t in (0:ℝ)..β, ∑ x, (stt ω t x).elim 0 fun l => Y.en l - μ * Y.q l)
    have a2 := h2 hb ω
    set x := Cs * (dtot ω + Tfail β ω / τ) with hx
    have a3 : |(⌈x⌉ : ℝ) + Z.card| ≤ |Cs| * (dtot ω + B1 * β / τ) + 1 + Z.card := by
      have c1 : |x| ≤ |Cs| * (dtot ω + B1 * β / τ) := by
        rw [hx, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ dtot ω + Tfail β ω / τ)]; gcongr
      have c2 := Int.ceil_lt_add_one x; have c3 := Int.le_ceil x; have c4 := abs_le.1 c1
      rw [abs_le]; constructor <;> [linarith [(Nat.cast_nonneg Z.card : (0:ℝ) ≤ Z.card)]; linarith]
    have a4 : κ * ((⌈x⌉ : ℝ) + Z.card) ≤ |κ| * (|Cs| * (dtot ω + B1 * β / τ) + 1 + Z.card) := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    have a5 : gt * Tfail β ω ≤ |gt| * (B1 * β) := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_of_nonneg t0]; gcongr
    nlinarith
  have e1 : GamZ Y μ κ Cs τ gt M Z ≤ ∫⁻ ω, ENNReal.ofReal (K * ∏ k, ja Y (|κ| * |Cs|) (ω.1.2.1 k)) ∂(Y.ref β) := by
    unfold GamZ nu
    rw [lintegral_withDensity_eq_lintegral_mul _ (jet_meas μ (by positivity)).ennreal_ofReal (tilt_meas hτ.le).ennreal_ofReal]
    refine (lintegral_mono' Measure.restrict_le_self fun ω => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (jet_nonneg _ _ _)]; exact ENNReal.ofReal_le_ofReal (pt ω)
  refine ne_top_of_le_ne_top ?_ e1
  set A : ℝ≥0∞ := ∑' v : Y.V, ENNReal.ofReal (ja Y (|κ| * |Cs|) v) with hA
  have A1 : A ≠ ⊤ := hs.tsum_ofReal_ne_top
  have Km : ∀ c : Y.Disc, ∫⁻ ω, ENNReal.ofReal (K * ∏ k, ja Y (|κ| * |Cs|) (ω.1.2.1 k)) ∂(((volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 β)).map (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c)) ≤
      (ENNReal.ofReal K * ENNReal.ofReal (β ^ c.1 / c.1.factorial)) * ∏ k, ENNReal.ofReal (ja Y (|κ| * |Cs|) (c.2.1 k)) := fun c => by
    have ms : Measurable (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c) := fun _ hs => (MeasurableSpace.measurableSet_iInf.1 hs c : _)
    rw [lintegral_map ((disc_meas fun c : Y.Disc => K * ∏ k, ja Y (|κ| * |Cs|) (c.2.1 k)).ennreal_ofReal) ms]
    show ∫⁻ (a : Fin c.fst → ℝ) in Simp c.fst β, ENNReal.ofReal (K * ∏ k, ja Y (|κ| * |Cs|) (c.2.1 k)) ∂volume ≤ _
    rw [lintegral_const, Measure.restrict_apply_univ,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun k _ => ja_nn _ _]
    calc _ ≤ (ENNReal.ofReal K * ∏ k, ENNReal.ofReal (ja Y (|κ| * |Cs|) (c.2.1 k))) * ENNReal.ofReal (β ^ c.1 / c.1.factorial) := by gcongr; exact vol_Simp _ _ hb
      _ = _ := by ring
  unfold Sys.ref; rw [lintegral_sum_measure]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum Km)
  rw [ENNReal.tsum_sigma']
  have inner : ∀ n : ℕ, ∑' x : (Fin n → Y.V) × (S → Option Y.Λ), (ENNReal.ofReal K * ENNReal.ofReal (β ^ n / n.factorial)) * ∏ k, ENNReal.ofReal (ja Y (|κ| * |Cs|) (x.1 k)) =
      (ENNReal.ofReal K * Fintype.card (S → Option Y.Λ)) * ENNReal.ofReal ((β * A.toReal) ^ n / n.factorial) := fun n => by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e : ENNReal.ofReal ((β * A.toReal) ^ n / n.factorial) = ENNReal.ofReal (β ^ n / n.factorial) * A ^ n := by
      rw [show (β * A.toReal) ^ n / n.factorial = β ^ n / n.factorial * A.toReal ^ n by rw [mul_pow]; ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal A1]
    rw [ENNReal.tsum_mul_left, FH.BR.tsum_fin_prod (fun v => ENNReal.ofReal (ja Y (|κ| * |Cs|) v)) n, ← hA, e]; ring
  rw [tsum_congr inner, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) (Real.summable_pow_div_factorial _).tsum_ofReal_ne_top
end
/-! ## the letters -/
section
variable {D : Local} (b : SBas D)
/-- series letters -/
def isS {s : FHG.Shape} : Lt s → Bool | .inr (.inr (.inr (.inr (.inr (.inr _))))) => true | _ => false
lemma fin_ns (s : FHG.Shape) : {l : Lt s | isS l = false}.Finite := by
  let f : (At s ⊕ (At s × At s) ⊕ FH.P.Bd s ⊕ (FH.P.Bd s × Bool) ⊕ (FH.P.Bd s × Bool) ⊕ (s.V × Bool)) → Lt s := fun
    | .inl a => .inl a
    | .inr (.inl a) => .inr (.inl a)
    | .inr (.inr (.inl a)) => .inr (.inr (.inl a))
    | .inr (.inr (.inr (.inl a))) => .inr (.inr (.inr (.inl a)))
    | .inr (.inr (.inr (.inr (.inl a)))) => .inr (.inr (.inr (.inr (.inl a))))
    | .inr (.inr (.inr (.inr (.inr a)))) => .inr (.inr (.inr (.inr (.inr (.inl a)))))
  refine (Set.finite_range f).subset fun l hl => ?_
  rcases l with a | a | a | a | a | a | a
  · exact ⟨.inl a, rfl⟩
  · exact ⟨.inr (.inl a), rfl⟩
  · exact ⟨.inr (.inr (.inl a)), rfl⟩
  · exact ⟨.inr (.inr (.inr (.inl a))), rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inl a)))), rfl⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inr a)))), rfl⟩
  · exact absurd hl (by unfold isS; simp)
/-- change of scale -/
lemma mat_scale {s : FHG.Shape} {ε : ℝ} (e0 : 0 < ε) (c : ℝ) (hor : Bool) (l : Lt s) (h : isS l = true) : l.mat D (ε * Real.exp c) hor = ((Real.exp (c * l.deg) * Real.exp (-(2 * c)) : ℝ) : ℂ) • l.mat D ε hor := by
  have ee : ∀ k : ℕ, (-(D.aStar * ((ε * Real.exp c : ℝ) : ℂ) ^ 2)⁻¹ * ((ε * Real.exp c : ℝ) : ℂ) ^ k : ℂ) = ((Real.exp (c * k) * Real.exp (-(2 * c)) : ℝ) : ℂ) * (-(D.aStar * (ε:ℂ) ^ 2)⁻¹ * (ε:ℂ) ^ k) := fun k => by
    have a : Real.exp (c * k) = Real.exp c ^ k := by rw [← Real.exp_nat_mul, mul_comm]
    have d : Real.exp (-(2 * c)) = (Real.exp c ^ 2)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [a, d]; push_cast; rw [mul_pow, mul_pow, mul_inv, mul_inv, mul_inv]; ring
  rcases l with a | a | a | a | a | a | a | a
  iterate 6 · exact absurd h (by unfold isS; simp)
  · show (if _ then _ else _) = _ • (if _ then _ else _)
    split_ifs
    · rw [smul_smul]; congr 1; have := ee (a.2.1.length + 2 * a.2.2.length + 1); rw [show ((Lt.deg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))) : Lt s) : ℕ) : ℝ) = ((a.2.1.length + 2 * a.2.2.length + 1 : ℕ) : ℝ) from rfl]; push_cast at this ⊢; exact this
    · rw [smul_zero]
  · show (if _ then _ else _) = _ • (if _ then _ else _)
    split_ifs
    · rw [smul_zero]
    · rw [smul_smul]; congr 1; have := ee (2 * (a.2.length + 1)); rw [show ((Lt.deg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))))) : Lt s) : ℕ) : ℝ) = ((2 * (a.2.length + 1) : ℕ) : ℝ) from rfl]; push_cast at this ⊢; exact this
theorem mat_summable (hD : D.Good) {ε : ℝ} (e0 : 0 < ε) (hor : Bool) {d : ℕ} (hd : 4 ≤ d) (c : ℝ) (β α : (FHG.tor d).V → b.Λ) :
    Summable fun l : Lt (FHG.tor d) => ‖sit b (FHG.tor d) (l.mat D ε hor) β α‖ * Real.exp (c * l.deg) := by
  have e1 : 0 < ε * Real.exp c := by positivity
  have h := (FH.PB.A16_all hD b e1 0 hd ⟨0, 0, 0, 1, hor⟩ 1).summable
  have h2 := ((Pi.summable.1 (Pi.summable.1 h β)) α).norm
  refine (fin_ns (FHG.tor d)).summable_compl_iff.1 ?_
  have h3 := (h2.mul_right (Real.exp (2 * c))).subtype {l : Lt (FHG.tor d) | isS l = false}ᶜ
  refine h3.congr fun ⟨l, hl⟩ => ?_
  have hl : isS l = true := by simpa using hl
  have f1 : ((if l.src = 0 then (1:ℂ) else ((1:ℝ):ℂ)) * l.fy ![((⟨0, 0, 0, 1, hor⟩ : FHG.Fld).b1 : ℂ), ((⟨0, 0, 0, 1, hor⟩ : FHG.Fld).b2 : ℂ), ((⟨0, 0, 0, 1, hor⟩ : FHG.Fld).v : ℂ), ((⟨0, 0, 0, 1, hor⟩ : FHG.Fld).s : ℂ)]) = 1 := by
    unfold Lt.fy; simp
  show ‖(((if l.src = 0 then (1:ℂ) else ((1:ℝ):ℂ)) * l.fy _) • sit b (FHG.tor d) (l.mat D (ε * Real.exp c) hor)) β α‖ * Real.exp (2 * c) = _
  rw [f1, one_smul, mat_scale e0 c hor l hl, ← FH.PB.sitL_ap, map_smul, FH.PB.sitL_ap, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.exp_neg]
  have : Real.exp (2 * c) ≠ 0 := (Real.exp_pos _).ne'
  show Real.exp (c * l.deg) * (Real.exp (2 * c))⁻¹ * ‖sit b (FHG.tor d) (l.mat D ε hor) β α‖ * Real.exp (2 * c) = ‖sit b (FHG.tor d) (l.mat D ε hor) β α‖ * Real.exp (c * l.deg)
  field_simp
/-- **`FH.PB.A25S` holds for every `κ`** -/
theorem A25S_of (hD : D.Good) {ε : ℝ} (e0 : 0 < ε) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (hd : 4 ≤ d) (κ : ℝ) : FH.PB.A25S b ε P hor d J κ := by
  intro Z
  refine GamZ_fin (Y := Ysy b ε hor d) _ _ _ _ _ _ one_pos Z ?_
  set c := |κ| * |(18:ℝ)|
  refine (summable_prod_of_nonneg fun v => ja_nn _ v).2 ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  refine summable_sum fun p _ => ?_
  have h := (mat_summable b hD e0 hor hd (c + ysF) p.2 p.1).mul_left |D.τ|
  refine h.congr fun l => ?_
  have e : ‖((D.τ * Real.exp (ysF * l.deg) : ℝ) : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) p.2 p.1‖ = |D.τ| * Real.exp (ysF * l.deg) * ‖sit b (FHG.tor d) (l.mat D ε hor) p.2 p.1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have g : ja (Ysy b ε hor d) c (l, p) = |D.τ| * Real.exp (ysF * l.deg) * ‖sit b (FHG.tor d) (l.mat D ε hor) p.2 p.1‖ * Real.exp (c * l.deg) := by
    show (‖(if l.skew then (0:ℂ) else _)‖ + ‖(if l.skew then _ else (0:ℂ))‖) * _ = _
    rw [← e]; split_ifs
    · rw [norm_zero, zero_add]; rfl
    · rw [norm_zero, add_zero]; rfl
  rw [g, add_mul, Real.exp_add]; ring
end
end FH.PC
#print axioms FH.PC.A25S_of
