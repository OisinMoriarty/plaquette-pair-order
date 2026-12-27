/-
Uniform D.10.2 concentration at compact ranges of amplitudes. The constants
cp and C' are independent of Hv, M, the directions and the amplitude range.
-/
import FH.DT_Tail
import FH.DT_Gain
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

/-- Simultaneous small-tilt, pressure error and constant estimates on the setting of D.10. -/
theorem fit10 {κ b e : ℝ} (hκ : 0 < κ) (hb : 0 < b) (he : 0 < e) (R K : ℝ) :
    ∃ d : ℝ, ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d ≤ m →
      0 < a ∧ a ≤ b ∧ R * (m : ℝ) ^ (2 + S.P.σ) ≤ e * (a ^ 2 * (m : ℝ) ^ 3) ∧
        K ≤ e * (a ^ 2 * (m : ℝ) ^ 3) := by
  by_cases hh : ∃ S D m a, Set10 A G14 P₀ c S D κ m a
  · obtain ⟨S,D,m,a,hs⟩ := hh
    obtain ⟨h0,h1⟩ := sig10 hs
    have e0 : 0 < e * κ ^ 2 := by positivity
    have t := (tendsto_rpow_atTop (show 0 < 2 + 20 * P₀.σ by positivity)).eventually_ge_atTop (K / (e * κ ^ 2))
    obtain ⟨d,hd⟩ := eventually_atTop.1 ((big h0 h1 κ⁻¹ b hb).and ((big h0 h1 R _ e0).and t))
    refine ⟨d,fun S D m a H hm => ?_⟩
    obtain ⟨a0,al,_⟩ := size_amp hκ H
    obtain ⟨⟨_,_,u,_⟩,⟨_,r,_⟩,k⟩ := hd _ hm
    have E := mul_le_mul_of_nonneg_left al he.le
    rw [← mul_assoc] at E
    rw [div_le_iff₀' e0] at k
    refine ⟨a0,H.amp.2.trans ?_,?_,k.trans E⟩
    · unfold γp; rw [H.ok.same.σ]; exact u
    · rw [H.ok.same.σ]; exact r.le.trans E
  · exact ⟨0,fun S D m a H _ => False.elim (hh ⟨S,D,m,a,H⟩)⟩

theorem probe_est {C₃ cp a M p e : ℝ} {u : V3_D} {m : ℕ} (hu : V3_D.sq u = 1)
    (hc : 0 < cp) (he : e ≤ cp / 4 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)) (i : Probe) :
    toll cp (8 * |C₃| + 2) M (a ^ 2 * (m : ℝ) ^ 3) i +
      (p + C₃ * V3_D.sq (tilt u (a*M) i) * (m : ℝ) ^ 3 + e) ≤
      p + 3 * cp / 4 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) := by
  have pp : 0 ≤ cp * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) := by positivity
  cases i with
  | none =>
    rw [toll,tilt,show V3_D.sq (0 : V3_D) = 0 by simp [V3_D.sq]]
    linarith
  | some k =>
    have hs : 0 ≤ V3_D.sq (tilt u (a*M) (some k)) := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h := mul_le_mul (le_abs_self C₃) (tilt_sq hu (a*M) (some k)) hs (abs_nonneg _)
    have h' := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)
    rw [toll]
    linarith [show 0 ≤ M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) by positivity]

theorem seven_exps {p L : ℝ} (h : Real.log 7 ≤ L / 8) :
    (∑ _ : Probe, er (Real.exp (p + 3 * L / 4))) ≤ er (Real.exp (-(L / 8))) * er (Real.exp (p + L)) := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  have card : Fintype.card Probe = 7 := by simp [Probe,Axis]
  rw [card,show ((7 : ℕ) : ℝ≥0∞) = er (Real.exp (Real.log 7)) by rw [Real.exp_log (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))


/-- Concentration, GP gain and finiteness for one unit vector and amplitude. -/
structure TailAt (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (cp C' M a : ℝ) (u : V3_D) : Prop where
  gain : lower (P.p * (m : ℝ) ^ 3 + cp * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)) (Zper P Φ m ((a*M) • u))
  fin : Zper P Φ m ((a*M) • u) ≠ ⊤
  tail : ZperF P Φ m ((a*M) • u) (FH.ind fun h => ¬ Ev10 P cp C' M a m u h) ≤
    er (Real.exp (-(cp / 8 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)))) * Zper P Φ m ((a*M) • u)

theorem unit_scale {a M : ℝ} (ha : 0 < a) (hM : 0 < M) {u : V3_D} (hu : V3_D.sq u = 1) :
    Real.sqrt (V3_D.sq ((a * M) • u)) = a * M := by
  rw [sq_smul,hu,mul_one,Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 500000 in
theorem tail_point {m : ℕ} (hm : 0 < m) {cp C₃ C b a M : ℝ} (hc : 0 < cp)
    (ha : 0 < a) (hM : 0 < M) {u : V3_D} (hu : V3_D.sq u = 1) {P : Params}
    {Φ : ℕ → History → ℝ} (ms : MeasT Φ m) (small : 2 * (a * M) ≤ b)
    (rem : C * (m : ℝ) ^ (2 + P.σ) ≤ cp / 4 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3))
    (seven : Real.log 7 ≤ cp / 8 * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3))
    (gain : lower (P.p * (m : ℝ) ^ 3 + cp * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3)) (Zper P Φ m ((a*M) • u)))
    (d2 : ∀ v : V3_D, Real.sqrt (V3_D.sq v) ≤ b → upper (Zper P Φ m v)
      (P.p * (m : ℝ) ^ 3 + C₃ * V3_D.sq v * (m : ℝ) ^ 3 + C * (m : ℝ) ^ (2 + P.σ))) :
    TailAt P Φ m cp (8 * |C₃| + 2) M a u := by
  refine ⟨gain, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (up_iff.1 (d2 _ ?_)), ?_⟩
  · rw [unit_scale ha hM hu]; linarith [mul_pos ha hM]
  set T := a ^ 2 * (m : ℝ) ^ 3
  set L := cp * M ^ 2 * T
  set p := P.p * (m : ℝ) ^ 3
  have h := seven_exps (p := p) (L := L) (by unfold L; linarith)
  rw [show cp / 8 * M ^ 2 * T = L / 8 by unfold L; ring]
  refine (shift_many ms (tilt u (a*M)) (toll cp (8 * |C₃| + 2) M T)
    (fun x hx => probe_tail hm ha hM (by positivity) hx)).trans ?_
  refine le_trans ?_ (h.trans (mul_le_mul_left' (low_iff.1 gain) _))
  refine Finset.sum_le_sum fun i _ => ?_
  have b' : Real.sqrt (V3_D.sq (tilt u (a*M) i)) ≤ b := by
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity,?_⟩) small
    linarith [tilt_sq hu (a*M) i]
  refine (mul_le_mul_left' (up_iff.1 (d2 _ b')) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [show 3 * L / 4 = 3 * cp / 4 * M ^ 2 * T by unfold L; ring]
  exact probe_est hu hc rem i

/-- Constants before the net, range of amplitudes or desired failure probability. -/
def TailLaw (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) (cp C' : ℝ) : Prop :=
  ∀ M > 0, ∀ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) → ∀ κ > 0, ∃ d : ℝ,
    ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d ≤ m → ∀ k, TailAt S.P (Ψ S) m cp C' M a (u k)


theorem rad10 {κ M : ℝ} (hM : 0 < M) :
    ∃ d : ℝ, ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d ≤ m → 2 * (a * M) ≤ rad S.P m := by
  by_cases hh : ∃ S D m a, Set10 A G14 P₀ c S D κ m a
  · obtain ⟨S,D,m,a,hs⟩ := hh
    obtain ⟨d,hd⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sig10 hs).1).eventually_ge_atTop (2*M*κ⁻¹))
    refine ⟨d,fun S D m a H hm => ?_⟩
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast H.pos
    have m0 : (0 : ℝ) < m := by linarith
    have h : 2 * M * κ⁻¹ ≤ (m : ℝ) ^ S.P.σ := by rw [H.ok.same.σ]; exact hd _ hm
    calc
      _ ≤ 2 * M * κ⁻¹ * (m : ℝ)^(-γp S.P) := by linarith [mul_le_mul_of_nonneg_left H.amp.2 hM.le]
      _ ≤ (m : ℝ) ^ S.P.σ * (m : ℝ)^(-γp S.P) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ rad S.P m := by
        unfold rad γp
        rw [← Real.rpow_add m0,← Real.rpow_add m0]
        have hδ : S.P.δ = S.P.σ / 8 := rfl
        exact le_min (Real.rpow_le_rpow_of_exponent_le m1 (by linarith [H.ok.exp.s1,H.ok.exp.σpos]))
          (Real.rpow_le_rpow_of_exponent_le m1 (by linarith [H.ok.exp.s1,H.ok.exp.σpos]))
  · exact ⟨0,fun S D m a H _ => False.elim (hh ⟨S,D,m,a,H⟩)⟩


theorem tail_law {cper : ℝ} (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ) :
    ∃ cp > 0, ∃ C' : ℝ, 0 < C' ∧ TailLaw A G14 P₀ c Ψ cp C' := by
  obtain ⟨C₃,C,m₀,dp⟩ := d2
  obtain ⟨m₁,me⟩ := ms
  have cc := gp.1
  let cp := cper / 8
  have hc : 0 < cp := by unfold cp; positivity
  refine ⟨cp,hc,8*|C₃|+2,by positivity,fun M hM N u hu κ hκ => ?_⟩
  choose d hd using fun k => gp_gain gp (A := A) ⟨C₃,C,m₀,dp⟩ ⟨m₁,me⟩ hκ hM (hu k)
  obtain ⟨Dg,Hg⟩ := (Set.finite_range d).bddAbove
  obtain ⟨Df,Hf⟩ := fit10 (A := A) (G14 := G14) (P₀ := P₀) (c := c) hκ
    zero_lt_one (show 0 < cp / 8 * M ^ 2 by positivity) C (Real.log 7)
  obtain ⟨Dr,Hr⟩ := rad10 (A := A) (G14 := G14) (P₀ := P₀) (c := c) (κ := κ) hM
  refine ⟨max Dg (max Df (max Dr (max m₀ m₁ : ℕ))), fun S D m a H hm k => ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨mg,mf,mr,mn⟩ := hm
  have mn' : max m₀ m₁ ≤ m := by exact_mod_cast mn
  obtain ⟨ha,_,u2,u3⟩ := Hf _ _ _ _ H mf
  refine tail_point H.pos hc ha hM (hu k) (me _ _ _ _ _ H (le_of_max_le_right mn')) (Hr _ _ _ _ H mr)
    ?_ u3 (hd k _ _ _ _ H ((Hg (Set.mem_range_self k)).trans mg))
    (dp S D H.ok H.prior H.tori m (le_of_max_le_left mn') H.dvd H.pos H.le)
  linarith [show 0 ≤ cp * M ^ 2 * (a ^ 2 * (m : ℝ) ^ 3) by positivity]

/-- D.10.2. The constants are chosen before the compact range of amplitudes. -/
theorem d102 {cper : ℝ} (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ) :
    D_10_2 A G14 P₀ c Ψ := by
  obtain ⟨cp,hc,C',_,tail⟩ := tail_law gp d2 ms
  refine ⟨cp,hc,C',fun H hH => ?_⟩
  let M := 4 * H / cp
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨N,u,hu,hv⟩ := net_hull hc C' hH hM (by unfold M; field_simp; exact le_rfl)
  refine ⟨M,hM,N,u,hu,hv,cp/8,by positivity,C' * M^2,fun κ hκ => ?_⟩
  obtain ⟨d,hd⟩ := tail _ hM N u hu κ hκ
  refine ⟨d,fun S D m a H hm k => ?_⟩
  exact ⟨(hd _ _ _ _ H hm k).tail, fun E _ => untilt_good H.pos (size_amp hκ H).1 hM (hu k) _ E⟩

end FH.DT
#print axioms FH.DT.tail_law
#print axioms FH.DT.d102

