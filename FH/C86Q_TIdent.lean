/-
C86Q_TIdent. `C86Q_Probes`, `C86Q_Ident` at the retained histories: the
identities `D84P.Probes` for `C86Q.path` from bounds at γ ∈ Ts only. The
identities between integrands hold on Ts and are integrated by `RQ.Tq_ae`.
-/
import FH.C86Q_TPath

open MeasureTheory Filter FH.C Function
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open RQ (EarlierT)
open FH.C86Q.Wire (H9T Sums)
open FH.HR.D84P (Responses Identities ExactBounds SecondJet FirstJet CrossTV PairTV)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- (H8) at the retained histories: one f for all normalized families -/
def H8T (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∃ f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ,
    (∀ {T' E : Type} [Fintype T'] [Fintype E] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ 8 → ∀ a, ∀ γ ∈ Ts d J, ∀ G,
        ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a γ G).mass ≤ f a) ∧ Sums b ε P hor d J c R₀ N f

local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

/-- the exponent agrees almost everywhere with a measurable function -/
theorem expo_meas (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) : AEMeasurable (expo b ε P hor d J c R₀ N) (muB P J 0 ∅) := by
  have hp : Interface.Probes b ε hor d J (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ)) (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) 8 :=
    probes_of (fun _ _ => by simp) (fun _ e => e.elim) (fun _ v => by simp; positivity) (fun _ e => e.elim)
  have h := (on_measT (hs _ _ _ hp) Finset.univ).zeroProbe
  have e (γ : HB d J) := pot_base (P := P) (c := c) (R₀ := R₀) (N := N) hD (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ))
    (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) γ
  have k : (fun γ : Ts d J => expo b ε P hor d J c R₀ N γ.1) = fun γ => (Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ))
      (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) N).on Finset.univ γ.1 ∅)).re := by
    funext γ; rw [e γ.1, Complex.ofReal_re]
  have m : Measurable fun γ : Ts d J => expo b ε P hor d J c R₀ N γ.1 := by rw [k]; exact Complex.measurable_re.comp h
  exact ⟨_, ind_meas P m, (RQ.Tq_ae P d J).mono fun γ hγ => (Set.indicator_of_mem hγ _).symm⟩

/-- integration against the law -/
theorem law_int (hD : D.Good) (hs : AllMeasT b ε P hor d J c R₀ N) (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N)
    {g : HB d J → ℝ} (hg : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) (muB P J 0 ∅)) :
    Integrable g (Interface.law b ε P hor d J c R₀ N) ∧
      Interface.Zeff b ε P hor d J c R₀ N * ∫ γ, g γ ∂Interface.law b ε P hor d J c R₀ N =
        ∫ γ, Real.exp (expo b ε P hor d J c R₀ N γ) * g γ ∂muB P J 0 ∅ := by
  have m : AEMeasurable (fun γ : HB d J => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N)) (muB P J 0 ∅) :=
    ((Real.measurable_exp.comp_aemeasurable (expo_meas hD hs)).div_const _).ennreal_ofReal
  have e (γ : HB d J) : (ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N)).toReal • g γ =
      (Interface.Zeff b ε P hor d J c R₀ N)⁻¹ * (Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) := by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have t : ∀ᵐ γ ∂muB P J 0 ∅, ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · refine (integrable_withDensity_iff_integrable_smul₀' m t).mpr ?_
    simp only [e]
    exact hg.const_mul _
  · have := integral_withDensity_eq_integral_toReal_smul₀ m t g
    simp only [e] at this
    rw [integral_const_mul] at this
    change _ * (∫ γ, g γ ∂((muB P J 0 ∅).withDensity fun γ => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N))) = _
    rw [show (∫ γ, g γ ∂((muB P J 0 ∅).withDensity fun γ => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N))) = _ from this]
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]

section legs
variable (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
include hD he hm

theorem pot_leg (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (s : Fin 4) (e : Fin n × Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    singletonCF s (.inr e) (winV P J c R₀ N q h₂ k n x ch γ) =
      phase ch * (corr P J c R₀ N q h₂ k (x e.1) (x (e.1+1)) ch e.2 γ : ℂ) := by
  have hf := on_fibre (N := N) (c := c) (R₀ := R₀) (P := P) (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) Finset.univ γ ∅
  have hc := wins_carry q h₂ (Wins.part n x ch) k e
  refine (congrArg (singletonCF s (.inr e)) hf).trans ?_
  by_cases h : ch = 2
  · have hp : phase ch = 1 := if_pos h
    have hc' : Carries ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) e 1 (win q h₂ k (x e.1) (x (e.1+1)) ch e.2) := hp ▸ hc
    rw [hp, one_mul, ← real_corr q h₂ he hm hD _ _ _ _ _ γ hγ]
    exact leg_real (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD s hc' _ γ ∅
  · have hp : phase ch = Complex.I := if_neg h
    have hc' : Carries ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) e Complex.I (win q h₂ k (x e.1) (x (e.1+1)) ch e.2) := hp ▸ hc
    rw [hp]
    exact leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD s hc' _ γ ∅

theorem integrand (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (e e' : Fin n × Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (one e) =
      (Real.exp (expo b ε P hor d J c R₀ N γ) : ℂ) * (phase ch * (seg P J c R₀ N q h₂ k x ch e.1 e.2 γ : ℂ)) ∧
    effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (duo e e') =
      (Real.exp (expo b ε P hor d J c R₀ N γ) : ℂ) * ((sg ch : ℂ) * ((seg P J c R₀ N q h₂ k x ch e.1 e.2 γ * seg P J c R₀ N q h₂ k x ch e'.1 e'.2 γ -
        ∑ j, (if (k:ℝ) + x e.1 < γ.1.2 j ∧ γ.1.2 j ≤ k + x (e.1+1) then chO q ch (γ.1.1.2.2 j) e.2 else 0) *
          (if (k:ℝ) + x e'.1 < γ.1.2 j ∧ γ.1.2 j ≤ k + x (e'.1+1) then chO q ch (γ.1.1.2.2 j) e'.2 else 0) : ℝ) : ℂ) +
        winV P J c R₀ N q h₂ k n x ch γ (duo e e')) := by
  obtain ⟨h1,h2⟩ := both_legs ((Wins.part n x ch).O q h₂ k) γ (winV P J c R₀ N q h₂ k n x ch γ) e e'
  have g1 (f : Fin n × Link d) : (∑ i, evf ((Wins.part n x ch).O q h₂ k) (γ.1.2 i) (γ.1.1.2.2 i) f) = phase ch * (evs (fun a => chO q ch a f.2) k (x f.1) (x (f.1+1)) γ.1 : ℂ) := by
    unfold evs
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ev_factor q h₂ x ch k _ _ f
  have g2 (s : Fin 4) (f : Fin n × Link d) : phase ch * (evs (fun a => chO q ch a f.2) k (x f.1) (x (f.1+1)) γ.1 : ℂ) +
      singletonCF s (.inr f) (winV P J c R₀ N q h₂ k n x ch γ) = phase ch * (seg P J c R₀ N q h₂ k x ch f.1 f.2 γ : ℂ) := by
    rw [pot_leg q h₂ hD he hm _ _ _ _ _ _ γ hγ]; unfold seg; push_cast; ring
  have hb : Complex.exp (Jet.zeroProbe (winV P J c R₀ N q h₂ k n x ch γ)) = (Real.exp (expo b ε P hor d J c R₀ N γ) : ℂ) := by
    rw [pot_base hD, Complex.ofReal_exp]
  rw [hb] at h1 h2
  beta_reduce at h1 h2
  constructor
  · refine Eq.trans h1 ?_
    rw [g1, g2]
  · refine Eq.trans h2 ?_
    rw [g1, g1, g2, g2]
    congr 2
    rw [Finset.sum_congr rfl fun i _ => by rw [ev_factor q h₂ x ch k _ _ e, ev_factor q h₂ x ch k _ _ e'],
      ← phase_sq]
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
end legs

theorem square_out (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (w : Link d → ℝ) (m : Fin n) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    (∑ i, ∑ j, (w i * w j : ℝ) * effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (duo (m,i) (m,j))).re =
      Real.exp (expo b ε P hor d J c R₀ N γ) * (rawU P J c R₀ N q h₂ k x ch w m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m)) := by
  have hd (i j : Link d) : ((w i * w j : ℝ) * effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (duo (m,i) (m,j))).re =
      Real.exp (expo b ε P hor d J c R₀ N γ) * (sg ch * ((w i * seg P J c R₀ N q h₂ k x ch m i γ) * (w j * seg P J c R₀ N q h₂ k x ch m j γ) -
        w i * (∑ l, (if (k:ℝ) + x m < γ.1.2 l ∧ γ.1.2 l ≤ k + x (m+1) then chO q ch (γ.1.1.2.2 l) i else 0) *
          (if (k:ℝ) + x m < γ.1.2 l ∧ γ.1.2 l ≤ k + x (m+1) then chO q ch (γ.1.1.2.2 l) j else 0)) * w j) +
        w i * hess P J c R₀ N q h₂ k n x ch γ m i j * w j) := by
    rw [(integrand q h₂ hD he hm k n x ch (m,i) (m,j) γ hγ).2]
    unfold hess
    rw [dif_pos m.isLt, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  rw [Complex.re_sum]
  simp only [Complex.re_sum, hd, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [same_event q w ch k (x m) (x (m+1)) γ.1]
  unfold rawU HR.D84P.quad
  simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]

theorem mass_cell {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (hp : Interface.Probes b ε hor d J r ρ τ 8) (h : H8T b ε P hor d J c R₀ N) (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    (z : RC d J) (γ : HB d J) (hγ : γ ∈ Ts d J) (G) :
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on {z} γ G).mass ≤ HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 := by
  obtain ⟨f,hf,hs⟩ := h
  have hf := hf r ρ τ hp
  refine (mass_sumJ _ fun T => ?_).1
  have e := hs 0 0 z (T.filter fun a => z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a) hL
    fun a ha => ⟨Nat.zero_le _, (Finset.mem_filter.mp ha).2⟩
  refine le_trans ?_ e
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold PotJ.read
  by_cases hz : z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a
  · rw [if_neg (fun hd => Finset.disjoint_left.mp hd hz (Finset.mem_singleton_self z)), if_pos hz, pow_zero, one_mul]
    exact hf a γ hγ G
  · rw [if_pos (Finset.disjoint_singleton_right.mpr hz), if_neg hz, Jet.mass_zero]

theorem hess_cross (hloc : LocT b ε hor d q h₂ P J c R₀ N) {k : ℕ} (hk : k < J) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) (ch : Fin 3)
    (hp8 : Interface.Probes b ε hor d J (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) 8)
    (h8 : H8T b ε P hor d J c R₀ N) (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    CrossTV n (hess P J c R₀ N q h₂ k n x ch γ) (HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0) := by
  have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hp.mono _ (by omega))
  have lo (m : Fin n) : 0 ≤ x m := hp.z ▸ mono 0 m (by omega) m.isLt.le
  have up (m : Fin n) : x (m+1) ≤ 1 := hp.o ▸ mono (m+1) n m.isLt le_rfl
  have at_cell (e e' f : Fin n × Link d) (hf : f = e ∨ f = e') :
      |(winV P J c R₀ N q h₂ k n x ch γ (duo e e')).re| ≤ ‖((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k)
        ((Wins.part n x ch).V q h₂ k) N).on {cel f.2 ⟨k,hk⟩} γ ∅) (duo e e')‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq (congrArg norm ?_))
    refine leg_cell q h₂ hloc (Wins.part n x ch) ⟨k,hk⟩ f (lo f.1) (up f.1) γ hγ ∅ (duo e e') ?_
    rcases hf with rfl | rfl
    · exact ⟨0, by simp [duo, one]⟩
    · exact ⟨1, by simp [duo]⟩
  have hh (m : Fin n) (i j) : hess P J c R₀ N q h₂ k n x ch γ m i j = (winV P J c R₀ N q h₂ k n x ch γ (duo (m,i) (m,j))).re := dif_pos m.isLt
  constructor
  · intro i
    simp only [Finset.sum_range, hh]
    rw [← Fintype.sum_prod_type (f := fun z : Link d × Fin n => |(winV P J c R₀ N q h₂ k n x ch γ (duo (z.2,i) (z.2,z.1))).re|)]
    refine (Finset.sum_le_sum fun z _ => at_cell (z.2,i) (z.2,z.1) (z.2,i) (.inl rfl)).trans
      ((part_mass _ (fun z : Link d × Fin n => duo (z.2,i) (z.2,z.1)) ?_).trans (mass_cell hp8 h8 hL (cel i ⟨k,hk⟩) γ hγ ∅))
    intro z z' h
    have := (duo_inj h).2
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
  · intro j
    simp only [Finset.sum_range, hh]
    rw [← Fintype.sum_prod_type (f := fun z : Link d × Fin n => |(winV P J c R₀ N q h₂ k n x ch γ (duo (z.2,z.1) (z.2,j))).re|)]
    refine (Finset.sum_le_sum fun z _ => at_cell (z.2,z.1) (z.2,j) (z.2,j) (.inr rfl)).trans
      ((part_mass _ (fun z : Link d × Fin n => duo (z.2,z.1) (z.2,j)) ?_).trans (mass_cell hp8 h8 hL (cel j ⟨k,hk⟩) γ hγ ∅))
    intro z z' h
    have := (duo_inj h).1
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)

/-- the three uses of H7 have the same shape -/
theorem second_law (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (hs : AllMeasT b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h8 : H8T b ε P hor d J c R₀ N)
    (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η δ₀ M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hM : 1 ≤ M)
    (hδ : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ M * δ₀)
    {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) (ch : Fin 3) (w : Link d → ℝ) (e : ℕ → ℝ) (U : ℕ → HB d J → ℝ)
    (hU : ∀ m < n, ∀ γ ∈ Ts d J, U m γ = rawU P J c R₀ N q h₂ k x ch w m γ)
    (he : ∀ m < n, e m = if ch = 2 then X.count w (x m) (x (m+1)) else X.signed (decide (ch = 0)) w (x m) (x (m+1))) :
    SecondJet (𝐐) M η δ₀ n w e U := by
  obtain ⟨Z, ⟨hZ,_,hmass⟩, -, hE⟩ := hex n x δ hp ch
  have hT := RQ.Tq_ae P d J
  have hTl := RQ.law_ae b ε P hor d J c R₀ N
  set z := Interface.Zeff b ε P hor d J c R₀ N with hz
  set μ := muB P J 0 (∅ : Finset (MkB d J)) with hμ
  let F := effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k
  let Y := Interface.effJ b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N
  have hF : ∀ u, Integrable (fun γ => F γ u) μ := hi n x δ hp ch
  have hY (u) : Y u = ∫ γ, F γ u ∂μ := rfl
  have hη : 0 ≤ η := by
    have := (Jet.mass_nn _).trans hmass
    exact nonneg_of_mul_nonneg_left this hZ
  let r : ℕ → Link d → Link d → ℝ := fun m i j => if h : m < n then ((Z - Y) (duo (⟨m,h⟩,i) (⟨m,h⟩,j))).re / z else 0
  have hr (m : Fin n) (i j) : r m i j = ((Z - Y) (duo (m,i) (m,j))).re / z := dif_pos m.isLt
  let G : Fin n → HB d J → ℂ := fun m γ => ∑ i, ∑ j, (w i * w j : ℝ) * F γ (duo (m,i) (m,j))
  have hG (m) : Integrable (G m) μ := integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hF _).const_mul _
  have hGI (m) : ∫ γ, G m γ ∂μ = ∑ i, ∑ j, (w i * w j : ℝ) * Y (duo (m,i) (m,j)) := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hF _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hF _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hY]
  have hpt (m : Fin n) (γ) (hγ : γ ∈ Ts d J) : (G m γ).re = Real.exp (expo b ε P hor d J c R₀ N γ) * (U m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m)) := by
    rw [hU m m.isLt γ hγ]
    exact square_out q h₂ hD h hm k n x ch w m γ hγ
  let g : HB d J → ℝ := fun γ => ∑ m ∈ Finset.range n, (U m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m))
  have hg (γ) (hγ : γ ∈ Ts d J) : Real.exp (expo b ε P hor d J c R₀ N γ) * g γ = ∑ m : Fin n, (G m γ).re := by
    simp only [g, Finset.sum_range, Finset.mul_sum, hpt _ γ hγ]
  have hgi : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) μ := by
    exact (integrable_finset_sum _ fun m _ => (hG m).re).congr (hT.mono fun γ hγ => (hg γ hγ).symm)
  obtain ⟨l1,l2⟩ := law_int hD hs hZ hgi
  refine ⟨fun γ => hess P J c R₀ N q h₂ k n x ch γ, r, ?_, ?_, l1, ?_⟩
  · refine hTl.mono fun γ hγ => CrossTV.le (hess_cross q h₂ hloc hk hp ch (part_probes q h₂ hD k n x hp.mono ch) h8 hL γ hγ) hδ
  · intro i j
    rw [Finset.sum_range]
    simp only [hr, abs_div, abs_of_pos hZ]
    rw [← Finset.sum_div, div_le_iff₀ hZ]
    calc ∑ m : Fin n, |((Z - Y) (duo (m,i) (m,j))).re| ≤ ∑ m : Fin n, ‖(Z - Y) (duo (m,i) (m,j))‖ :=
          Finset.sum_le_sum fun m _ => Complex.abs_re_le_norm _
      _ ≤ (Z - Y).mass := part_mass _ (fun m : Fin n => duo (m,i) (m,j)) fun m m' hh => congrArg Prod.fst (duo_inj hh).1
      _ ≤ η * z := hmass
      _ ≤ M * η * z := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη hM) hZ.le
  · have key (m : Fin n) : z * e m = (∫ γ, (G m γ).re ∂μ) + z * HR.D84P.quad w (r m) := by
      have e1 : ((z * e m : ℝ) : ℂ) = ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) := by
        rw [he m m.isLt]; exact (hE w m).symm
      have e2 : ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) = (∫ γ, G m γ ∂μ) + ∑ i, ∑ j, (w i * w j : ℝ) * (Z - Y) (duo (m,i) (m,j)) := by
        rw [hGI, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (Z - Y) (duo (m,i) (m,j)) = Z (duo (m,i) (m,j)) - Y (duo (m,i) (m,j)) from rfl]
        ring
      have e3 := congrArg Complex.re (e1.trans e2)
      rw [Complex.ofReal_re, Complex.add_re] at e3
      have e4 : (∫ γ, G m γ ∂μ).re = ∫ γ, (G m γ).re ∂μ := (integral_re (hG m)).symm
      rw [e4] at e3
      rw [e3]
      congr 1
      unfold HR.D84P.quad
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul, hr]
      field_simp
    have e5 : z * ∑ m ∈ Finset.range n, e m = z * ((∫ γ, g γ ∂Interface.law b ε P hor d J c R₀ N) + ∑ m ∈ Finset.range n, HR.D84P.quad w (r m)) := by
      rw [mul_add, l2, integral_congr_ae (hT.mono fun γ hγ => hg γ hγ)]
      have e6 : ∫ γ, ∑ m : Fin n, (G m γ).re ∂muB P J 0 ∅ = ∑ m : Fin n, ∫ γ, (G m γ).re ∂muB P J 0 ∅ :=
        integral_finset_sum _ fun m _ => (hG m).re
      rw [e6, Finset.sum_range, Finset.sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => key m
    exact mul_left_cancel₀ hZ.ne' e5

theorem first_law (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (hs : AllMeasT b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N)
    {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hM : 1 ≤ M) (i : Link d) : FirstJet (𝐐) k M η i (X.one i) := by
  let x : ℕ → ℝ := fun m => (m:ℝ)
  obtain ⟨Z, ⟨hZ,_,hmass⟩, hE, -⟩ := hex 1 x 1 unit_part 2
  have hT := RQ.Tq_ae P d J
  have hTl := RQ.law_ae b ε P hor d J c R₀ N
  have hE := hE rfl i
  rw [Fin.sum_univ_one] at hE
  let F := effI b ε hor d q h₂ P J c R₀ N (Wins.part 1 x 2) k
  let Y := Interface.effJ b ε P hor d J c R₀ (noRead J) ((Wins.part 1 x 2).O q h₂ k) ((Wins.part 1 x 2).V q h₂ k) N
  have hF := hi 1 x 1 unit_part 2 (one ((0 : Fin 1),i))
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((Jet.mass_nn _).trans hmass) hZ
  have x0 : x ((0 : Fin 1) : ℕ) = 0 := by simp [x]
  have x1 : x ((0 : Fin 1) + 1 : ℕ) = 1 := by simp [x]
  have hpt (γ : HB d J) (hγ : γ ∈ Ts d J) : (F γ (one ((0 : Fin 1),i))).re = Real.exp (expo b ε P hor d J c R₀ N γ) *
      ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ) := by
    have a := (integrand q h₂ hD h hm k 1 x 2 ((0 : Fin 1),i) (0,i) γ hγ).1
    have a' := congrArg Complex.re a
    rw [Complex.re_ofReal_mul, show phase 2 = 1 from if_pos rfl, one_mul, Complex.ofReal_re] at a'
    refine a'.trans ?_
    unfold seg
    rw [x0, x1]
    congr 2
    exact (evs_inc (onLink i) k le_rfl zero_le_one γ.1).symm
  have hgi : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ)) (muB P J 0 ∅) := by
    refine Integrable.congr hF.re (hT.mono hpt)
  obtain ⟨l1,l2⟩ := law_int hD hs hZ hgi
  refine ⟨fun γ => corr P J c R₀ N q h₂ k 0 1 2 i γ, ((Z - Y) (one ((0 : Fin 1),i))).re / Interface.Zeff b ε P hor d J c R₀ N,
    hTl.mono fun γ hγ => corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 2 0 1 le_rfl zero_le_one le_rfl γ hγ, ?_, l1, ?_⟩
  · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact (Complex.abs_re_le_norm _).trans ((Jet.le_mass _ _).trans (hmass.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη hM) hZ.le)))
  · refine mul_left_cancel₀ hZ.ne' ?_
    rw [mul_add, mul_div_cancel₀ _ hZ.ne']
    change _ = Interface.Zeff b ε P hor d J c R₀ N * (∫ γ, ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ) ∂Interface.law b ε P hor d J c R₀ N) + _
    rw [l2]
    have e3 := congrArg Complex.re hE
    rw [Complex.ofReal_re] at e3
    rw [← e3, ← integral_congr_ae (hT.mono hpt)]
    have e4 : ∫ γ, (F γ (one ((0 : Fin 1),i))).re ∂muB P J 0 ∅ = (Y (one ((0 : Fin 1),i))).re := integral_re hF
    rw [e4]
    change _ = _ + (Z (one ((0 : Fin 1),i)) - Y (one ((0 : Fin 1),i))).re
    rw [Complex.sub_re]; ring

/-- `probes` of `Q84.Law` -/
theorem probes (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (hs : AllMeasT b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h8 : H8T b ε P hor d J c R₀ N)
    (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) (hR : 1 ≤ R₀)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hX : ExactBounds X M) (hM : 2 ≤ M)
    (hd : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ δ₀) : HR.D84P.Probes (𝐐) k M η δ₀ := by
  have hd' : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ M * δ₀ := hd.trans (le_mul_of_one_le_left hδ (by linarith))
  have grow {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) : ∀ m < n, 0 ≤ x m ∧ x m ≤ x (m+1) ∧ x (m+1) ≤ 1 := by
    have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
      intro i j hij
      induction hij with
      | refl => exact fun _ => le_rfl
      | step _ ih => exact fun h => (ih (by omega)).trans (hp.mono _ (by omega))
    exact fun m hm => ⟨hp.z ▸ mono 0 m (by omega) hm.le, hp.mono m hm, hp.o ▸ mono (m+1) n hm le_rfl⟩
  have hTl := RQ.law_ae b ε P hor d J c R₀ N
  refine ⟨X, ⟨?_, fun i => first_law q h₂ hD h hm hs hloc h9 hν hδ hC hk hi hex (by linarith) i, ?_, ?_⟩, hX⟩
  · refine hTl.mono fun γ hγ i => ?_
    have a := modulus q h₂ hD h hm hloc h9 hk i 0 (1/2) le_rfl (by norm_num) (by norm_num) (by norm_num) γ hγ
    have a' := modulus q h₂ hD h hm hloc h9 hk i (1/2) 1 (by norm_num) (by norm_num) le_rfl (by norm_num) γ hγ
    rw [show (1:ℝ)/2 - 0 = 1/2 by ring] at a
    rw [show (1:ℝ) - 1/2 = 1/2 by ring] at a'
    have v := varpi_half (Cs := Cs) (ν := c.ν) (δ₀ := δ₀) hR
    have s : (𝐐).inc (𝐐).Dl i k 0 1 γ = (𝐐).inc (𝐐).Dl i k 0 (1/2) γ + (𝐐).inc (𝐐).Dl i k (1/2) 1 γ := by
      unfold HR.Path.inc; ring
    rw [s]
    nlinarith
  · intro w n x δ _ _ hp
    have g := grow hp
    refine ⟨fun m γ => ∑ i, w i * corr P J c R₀ N q h₂ k (x m) (x (m+1)) 2 i γ, ?_, ?_⟩
    · refine hTl.mono fun γ hγ m hm' => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 2 _ _ (g m hm').1 (g m hm').2.1 (g m hm').2.2 γ hγ) (abs_nonneg _)
    · refine second_law q h₂ hD h hm hs hloc h8 hL hk hi hex (by linarith) hd' hp 2 w _ _ (fun m hm' γ hγ => ?_) (fun m _ => by rw [if_pos rfl])
      have inc (i : Link d) : (𝐐).inc (𝐐).K i k (x m) (x (m+1)) γ = evs (onLink i) k (x m) (x (m+1)) γ.1 :=
        evs_inc (onLink i) k (g m hm').1 (g m hm').2.1 γ.1
      have sq1 (i : Link d) : evs (fun a => chO q 2 a i ^ 2) k (x m) (x (m+1)) γ.1 = evs (onLink i) k (x m) (x (m+1)) γ.1 := by
        congr 1
        funext a
        change onLink i a ^ 2 = onLink i a
        unfold onLink
        split
        · split <;> norm_num
        · norm_num
      unfold rawU HR.Path.X
      simp only [inc, sq1, show sg 2 = 1 from if_pos rfl, one_mul, ← Finset.sum_add_distrib, ← mul_add]
      rfl
  · intro bb w n x δ hp
    have g := grow hp
    let ch : Fin 3 := if bb then 0 else 1
    have c2 : ch ≠ 2 := by cases bb <;> simp [ch]
    have cb : decide (ch = 0) = bb := by cases bb <;> simp [ch]
    refine ⟨fun m i γ => evs (fun a => chO q ch a i ^ 2) k (x m) (x (m+1)) γ.1, ?_, ?_⟩
    · refine hTl.mono fun γ hγ m hm' i => ?_
      rw [show (𝐐).inc (𝐐).K i k (x m) (x (m+1)) γ = evs (onLink i) k (x m) (x (m+1)) γ.1 from
        evs_inc (onLink i) k (g m hm').1 (g m hm').2.1 γ.1]
      refine (le_abs_self _).trans (evs_abs (fun a => ?_) _ _ _ _)
      rw [abs_pow, show (4:ℝ) * onLink i a = (2 * onLink i a) ^ 2 by
        unfold onLink; split
        · split <;> norm_num
        · norm_num]
      exact pow_le_pow_left₀ (abs_nonneg _) (chO_le q ch a i) 2
    · refine second_law q h₂ hD h hm hs hloc h8 hL hk hi hex (by linarith) hd' hp ch w _ _ (fun m hm' γ hγ => ?_) (fun m _ => by rw [if_neg c2, cb])
      have inc (i : Link d) : (𝐐).inc (HR.D84P.field (𝐐) bb) i k (x m) (x (m+1)) γ = seg P J c R₀ N q h₂ k x ch m i γ := by
        cases bb
        · exact wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 1 i _ _ (g m hm').1 (g m hm').2.1 γ hγ
        · exact wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 0 i _ _ (g m hm').1 (g m hm').2.1 γ hγ
      unfold rawU HR.Path.X
      simp only [inc, show sg ch = -1 from if_neg c2]
      ring

#print axioms second_law
#print axioms first_law
#print axioms probes
end FH.C86Q.TT
