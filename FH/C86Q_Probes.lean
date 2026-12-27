/-
C86Q_Probes. H.7 for the concrete windows, read as the identities of H.10
(`FH.HR.D84P.Probes`) on the concrete path. The exact side enters through
`Exact` (jet of the exact trace and its numbers) and `ExactBounds`.
-/
import FH.C86Q_Second

open MeasureTheory Filter FH.C Function
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86P.Physical (Earlier Lists)
open FH.HR.D84P (Responses Identities ExactBounds SecondJet FirstJet CrossTV PairTV)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-! ### the scalar weight -/

variable (b ε P hor d J c R₀ N) in
/-- exponent of the density of the law -/
def expo (γ : HB d J) : ℝ := ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re

theorem pot_base (hD : D.Good) {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (γ : HB d J) :
    Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) = (expo b ε P hor d J c R₀ N γ : ℂ) := by
  let q0 : Couplings b ε hor d := ⟨fun _ _ => 0, fun _ _ => 0, fun a i => by simpa using onLink_nn i a, fun v => by
    simp only [abs_zero, Finset.sum_const_zero]; positivity⟩
  let F : Wins d Unit := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => ((0,0),false), fun _ => Complex.I⟩
  let s : Slope b ε hor d := Slope.zero
  have hs : Carries (fun u a (_ : Unit) => Complex.I * (s.o u a : ℂ))
      (fun u v (_ : Unit) => C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (s.w u v : ℂ))) () Complex.I s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h1 := leg_base (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD hs γ ∅
  have a1 := (C86Z.Physical.torus_proj b ε P hor d J c.κ (noRead J) (fun u a (_ : Unit) => Complex.I * (s.o u a : ℂ))
      (fun u v (_ : Unit) => C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (s.w u v : ℂ))) c R₀ N).1.on Finset.univ γ ∅
  have a2 := (C86Z.Physical.torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1.on Finset.univ γ ∅
  exact a2.trans (a1.symm.trans h1)

theorem expo_meas (hD : D.Good) (hs : AllMeasured b ε P hor d J c R₀ N) : Measurable (expo b ε P hor d J c R₀ N) := by
  have hp : Interface.Probes b ε hor d J (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ)) (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) 8 :=
    probes_of (fun _ _ => by simp) (fun _ e => e.elim) (fun _ v => by simp; positivity) (fun _ e => e.elim)
  have h := (on_meas (hs _ _ _ hp) Finset.univ).zeroProbe
  have e (γ : HB d J) := pot_base (P := P) (c := c) (R₀ := R₀) (N := N) hD (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ))
    (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) γ
  have : expo b ε P hor d J c R₀ N = fun γ => (Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ (noRead J) (fun _ (_ : Ac d) (e : Empty) => (e.elim : ℂ))
      (fun _ (_ : (Ysy b ε hor d).V) e => (e.elim : ℂ)) N).on Finset.univ γ ∅)).re := by
    funext γ; rw [e γ, Complex.ofReal_re]
  rw [this]
  exact Complex.measurable_re.comp h

/-- integration against the law -/
theorem law_int (hD : D.Good) (hs : AllMeasured b ε P hor d J c R₀ N) (hZ : 0 < Interface.Zeff b ε P hor d J c R₀ N)
    {g : HB d J → ℝ} (hg : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) (muB P J 0 ∅)) :
    Integrable g (Interface.law b ε P hor d J c R₀ N) ∧
      Interface.Zeff b ε P hor d J c R₀ N * ∫ γ, g γ ∂Interface.law b ε P hor d J c R₀ N =
        ∫ γ, Real.exp (expo b ε P hor d J c R₀ N γ) * g γ ∂muB P J 0 ∅ := by
  have m : Measurable fun γ : HB d J => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N) :=
    ((Real.measurable_exp.comp (expo_meas hD hs)).div_const _).ennreal_ofReal
  have e (γ : HB d J) : (ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N)).toReal • g γ =
      (Interface.Zeff b ε P hor d J c R₀ N)⁻¹ * (Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) := by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have t : ∀ᵐ γ ∂muB P J 0 ∅, ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · refine (integrable_withDensity_iff_integrable_smul' m t).mpr ?_
    simp only [e]
    exact hg.const_mul _
  · have := integral_withDensity_eq_integral_toReal_smul m t g
    simp only [e] at this
    rw [integral_const_mul] at this
    change _ * (∫ γ, g γ ∂((muB P J 0 ∅).withDensity fun γ => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N))) = _
    rw [show (∫ γ, g γ ∂((muB P J 0 ∅).withDensity fun γ => ENNReal.ofReal (Real.exp (expo b ε P hor d J c R₀ N γ) / Interface.Zeff b ε P hor d J c R₀ N))) = _ from this]
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]

/-! ### the legs of the windows -/

/-- W in the window number m -/
def seg (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (k : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (m : ℕ) (i : Link d) (γ : HB d J) : ℝ :=
  evs (fun a => chO q ch a i) k (x m) (x (m+1)) γ.1 + corr P J c R₀ N q h₂ k (x m) (x (m+1)) ch i γ

/-- the potential with the probes of the windows -/
abbrev winV (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (γ : HB d J) : Jet (C86Z.Coord Empty (Pl d) (Fin n × Link d)) :=
  (Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N).on Finset.univ γ ∅

/-- second logarithmic derivative -/
def hess (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (γ : HB d J) (m : ℕ) (i j : Link d) : ℝ :=
  if h : m < n then (winV P J c R₀ N q h₂ k n x ch γ (duo (⟨m,h⟩,i) (⟨m,h⟩,j))).re else 0

/-- sign of the square: + for l, - for a and z -/
def sg (ch : Fin 3) : ℝ := if ch = 2 then 1 else -1
theorem phase_sq (ch : Fin 3) : phase ch * phase ch = (sg ch : ℂ) := by
  unfold phase sg; split <;> simp

theorem ev_factor {n : ℕ} (x : ℕ → ℝ) (ch : Fin 3) (k : ℕ) (t : ℝ) (a : Ac d) (e : Fin n × Link d) :
    evf ((Wins.part n x ch).O q h₂ k) t a e =
    phase ch * ((if (k:ℝ) + x e.1 < t ∧ t ≤ k + x (e.1+1) then chO q ch a e.2 else 0 : ℝ) : ℂ) := by
  rcases a with a | a
  · rfl
  · have : chO q ch (.inr a) e.2 = 0 := by
      have := chO_le q ch (.inr a) e.2
      simp only [onLink, mul_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp [this, evf]

section legs
variable (hD : D.Good) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
  (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : AllMoments b ε P hor d J c R₀ N)
include hD hr hl hm

theorem pot_leg (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (s : Fin 4) (e : Fin n × Link d) (γ : HB d J) :
    singletonCF s (.inr e) (winV P J c R₀ N q h₂ k n x ch γ) =
      phase ch * (corr P J c R₀ N q h₂ k (x e.1) (x (e.1+1)) ch e.2 γ : ℂ) := by
  have hf := on_fibre (N := N) (c := c) (R₀ := R₀) (P := P) (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) Finset.univ γ ∅
  have hc := wins_carry q h₂ (Wins.part n x ch) k e
  refine (congrArg (singletonCF s (.inr e)) hf).trans ?_
  by_cases h : ch = 2
  · have hp : phase ch = 1 := if_pos h
    have hc' : Carries ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) e 1 (win q h₂ k (x e.1) (x (e.1+1)) ch e.2) := hp ▸ hc
    rw [hp, one_mul, ← real_corr q h₂ hr hl hm hD]
    exact leg_real (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD s hc' _ γ ∅
  · have hp : phase ch = Complex.I := if_neg h
    have hc' : Carries ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) e Complex.I (win q h₂ k (x e.1) (x (e.1+1)) ch e.2) := hp ▸ hc
    rw [hp]
    exact leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD s hc' _ γ ∅

theorem integrand (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (e e' : Fin n × Link d) (γ : HB d J) :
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
    rw [pot_leg q h₂ hD hr hl hm]; unfold seg; push_cast; ring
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

theorem one_link {i j : Link d} (h : i ≠ j) (ch : Fin 3) (a : Ac d) : chO q ch a i * chO q ch a j = 0 := by
  have hz (i : Link d) (h0 : onLink i a = 0) : chO q ch a i = 0 := by
    have := chO_le q ch a i
    rw [h0, mul_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have : onLink i a = 0 ∨ onLink j a = 0 := by
    unfold onLink; split
    · split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) h
      all_goals simp
    · simp
  rcases this with h0 | h0
  · rw [hz i h0, zero_mul]
  · rw [hz j h0, mul_zero]

/-- same-event terms are diagonal in the bonds -/
theorem same_event (w : Link d → ℝ) (ch : Fin 3) (k : ℕ) (s t : ℝ) (ω : Hs d) :
    ∑ i, ∑ j, w i * (∑ l, (if (k:ℝ) + s < ω.2 l ∧ ω.2 l ≤ k + t then chO q ch (ω.1.2.2 l) i else 0) *
      (if (k:ℝ) + s < ω.2 l ∧ ω.2 l ≤ k + t then chO q ch (ω.1.2.2 l) j else 0)) * w j =
    ∑ i, w i ^ 2 * evs (fun a => chO q ch a i ^ 2) k s t ω := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · unfold evs
    rw [show (∑ l, (if (k:ℝ) + s < ω.2 l ∧ ω.2 l ≤ k + t then chO q ch (ω.1.2.2 l) i else 0) *
      (if (k:ℝ) + s < ω.2 l ∧ ω.2 l ≤ k + t then chO q ch (ω.1.2.2 l) i else 0)) =
      ∑ l, if (k:ℝ) + s < ω.2 l ∧ ω.2 l ≤ k + t then chO q ch (ω.1.2.2 l) i ^ 2 else 0 from
      Finset.sum_congr rfl fun l _ => by split_ifs <;> ring]
    ring
  · intro j _ hj
    rw [Finset.sum_eq_zero, mul_zero, zero_mul]
    intro l _
    split_ifs
    · exact one_link q hj.symm ch _
    all_goals simp
  · exact fun h => absurd (Finset.mem_univ i) h

/-- U of (H16) before it is matched to A, C or K -/
def rawU (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (k : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (w : Link d → ℝ) (m : ℕ) (γ : HB d J) : ℝ :=
  sg ch * ((∑ i, w i * seg P J c R₀ N q h₂ k x ch m i γ) ^ 2 -
    ∑ i, w i ^ 2 * evs (fun a => chO q ch a i ^ 2) k (x m) (x (m+1)) γ.1)

theorem square_out (hD : D.Good) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : AllMoments b ε P hor d J c R₀ N)
    (k n : ℕ) (x : ℕ → ℝ) (ch : Fin 3) (w : Link d → ℝ) (m : Fin n) (γ : HB d J) :
    (∑ i, ∑ j, (w i * w j : ℝ) * effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (duo (m,i) (m,j))).re =
      Real.exp (expo b ε P hor d J c R₀ N γ) * (rawU P J c R₀ N q h₂ k x ch w m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m)) := by
  have hd (i j : Link d) : ((w i * w j : ℝ) * effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k γ (duo (m,i) (m,j))).re =
      Real.exp (expo b ε P hor d J c R₀ N γ) * (sg ch * ((w i * seg P J c R₀ N q h₂ k x ch m i γ) * (w j * seg P J c R₀ N q h₂ k x ch m j γ) -
        w i * (∑ l, (if (k:ℝ) + x m < γ.1.2 l ∧ γ.1.2 l ≤ k + x (m+1) then chO q ch (γ.1.1.2.2 l) i else 0) *
          (if (k:ℝ) + x m < γ.1.2 l ∧ γ.1.2 l ≤ k + x (m+1) then chO q ch (γ.1.1.2.2 l) j else 0)) * w j) +
        w i * hess P J c R₀ N q h₂ k n x ch γ m i j * w j) := by
    rw [(integrand q h₂ hD hr hl hm k n x ch (m,i) (m,j) γ).2]
    unfold hess
    rw [dif_pos m.isLt, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  rw [Complex.re_sum]
  simp only [Complex.re_sum, hd, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [same_event q w ch k (x m) (x (m+1)) γ.1]
  unfold rawU HR.D84P.quad
  simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]

/-! ### the bounds -/

theorem mass_cell {T E : Type} [Fintype T] [Fintype E] {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h : Interface.H8 b ε P hor d J c R₀ r ρ τ N) (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    (z : RC d J) (γ : HB d J) (G) :
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on {z} γ G).mass ≤ HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 := by
  obtain ⟨f,hf,hs⟩ := h
  refine (mass_sumJ _ fun T => ?_).1
  have e := hs 0 0 z (T.filter fun a => z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a) hL
    fun a ha => ⟨Nat.zero_le _, (Finset.mem_filter.mp ha).2⟩
  refine le_trans ?_ e
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold PotJ.read
  by_cases hz : z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a
  · rw [if_neg (fun hd => Finset.disjoint_left.mp hd hz (Finset.mem_singleton_self z)), if_pos hz, pow_zero, one_mul]
    exact hf a γ G
  · rw [if_pos (Finset.disjoint_singleton_right.mpr hz), if_neg hz, Jet.mass_zero]

omit [NeZero J] in
/-- distinct slots cost at most the mass -/
theorem part_mass {E ι : Type} [Fintype E] [Fintype ι] (X : Jet (C86Z.Coord Empty (Pl d) E)) (f : ι → Slot (C86Z.Coord Empty (Pl d) E))
    (hf : Injective f) : ∑ i, ‖X (f i)‖ ≤ X.mass := by
  unfold Jet.mass
  rw [← Finset.sum_image (f := fun u => ‖X u‖) (s := Finset.univ) (g := f) fun a _ b _ h => hf h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

omit [NeZero d] [NeZero J] in
theorem duo_inj {E : Type} {e e' f f' : E} (h : duo (d := d) e e' = duo f f') : e = f ∧ e' = f' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [duo, one] at h0 h1
  exact ⟨h0,h1⟩

theorem hess_cross (hloc : Located b ε hor d q h₂ P J c R₀ N) {k : ℕ} (hk : k < J) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) (ch : Fin 3)
    (h8 : Interface.H8 b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N)
    (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀) (γ : HB d J) :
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
    refine leg_cell q h₂ hloc (Wins.part n x ch) ⟨k,hk⟩ f (lo f.1) (up f.1) γ ∅ (duo e e') ?_
    rcases hf with rfl | rfl
    · exact ⟨0, by simp [duo, one]⟩
    · exact ⟨1, by simp [duo]⟩
  have hh (m : Fin n) (i j) : hess P J c R₀ N q h₂ k n x ch γ m i j = (winV P J c R₀ N q h₂ k n x ch γ (duo (m,i) (m,j))).re := dif_pos m.isLt
  constructor
  · intro i
    simp only [Finset.sum_range, hh]
    rw [← Fintype.sum_prod_type (f := fun z : Link d × Fin n => |(winV P J c R₀ N q h₂ k n x ch γ (duo (z.2,i) (z.2,z.1))).re|)]
    refine (Finset.sum_le_sum fun z _ => at_cell (z.2,i) (z.2,z.1) (z.2,i) (.inl rfl)).trans
      ((part_mass _ (fun z : Link d × Fin n => duo (z.2,i) (z.2,z.1)) ?_).trans (mass_cell h8 hL (cel i ⟨k,hk⟩) γ ∅))
    intro z z' h
    have := (duo_inj h).2
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
  · intro j
    simp only [Finset.sum_range, hh]
    rw [← Fintype.sum_prod_type (f := fun z : Link d × Fin n => |(winV P J c R₀ N q h₂ k n x ch γ (duo (z.2,z.1) (z.2,j))).re|)]
    refine (Finset.sum_le_sum fun z _ => at_cell (z.2,z.1) (z.2,j) (z.2,j) (.inr rfl)).trans
      ((part_mass _ (fun z : Link d × Fin n => duo (z.2,z.1) (z.2,j)) ?_).trans (mass_cell h8 hL (cel j ⟨k,hk⟩) γ ∅))
    intro z z' h
    have := (duo_inj h).1
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)

#print axioms law_int
#print axioms integrand
#print axioms square_out
#print axioms hess_cross
end FH.C86Q
