/-
FH.W13L_Final. `sharp`, `three`, `four` of `Q84.Need.Request` and `C86Q.Exact` from the localized bound on the nonempty lists
(v27 l. 2290), on the retained histories. CONDITIONAL. Hypotheses which are not proved here:
* `RQ.EarlierT` (from the restricted bridge, `RQ.region_of_test`);
* `Pre5` at N on the retained model (`NP.Part.Cover.prior` gives it from (LC_j), j < N, and the primitive family);
* `FH.HY.TopR` at N, that is (C25), Theorem G.10;
* `Deep`: the volume is large, and R_N^ν beats 60 log(volume);
* the INPUT identity `Junction.JetExact`, for the tied data and their cuts (`JTie`), or for the windows (`JWin`).
The threshold V₀ comes after the number n of density times and the probe bound B; η = N^{-40} does not depend on the
number of bins.
-/
import FH.W13L_Apply
import FH.W13_Need
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys FH.V84Z FH.Q84.Need
open FH.RiskH.NP.Part (keep pot fam agrees)
open FH.RiskH.NP.General (chosen)
attribute [local instance] Wt.loc

/-- the final number is below N^{-40} -/
theorem small_num {k V x : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ V) (hV : 2 * k ≤ V) (hx : 60 * Real.log V ≤ x) :
    k * V^12 * (Real.exp (V * Real.exp (-x)) - 1) ≤ (V^40)⁻¹ := by
  have v0 : 0 < V := by linarith
  have e : Real.exp (-x) ≤ (V^60)⁻¹ := by
    refine (Real.exp_le_exp.2 (neg_le_neg hx)).trans (le_of_eq ?_)
    rw [Real.exp_neg, show 60 * Real.log V = ((60:ℕ):ℝ) * Real.log V by norm_num, Real.exp_nat_mul, Real.exp_log v0]
  have y1 : V * Real.exp (-x) ≤ (V^59)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left e v0.le).trans (le_of_eq ?_)
    field_simp
  have y0 : 0 ≤ V * Real.exp (-x) := by positivity
  have y2 : (V^59)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have z := Real.abs_exp_sub_one_le (x := V * Real.exp (-x)) (by rw [abs_of_nonneg y0]; exact y1.trans y2)
  rw [abs_of_nonneg y0] at z
  have z' : Real.exp (V * Real.exp (-x)) - 1 ≤ 2 * (V^59)⁻¹ := (le_abs_self _).trans (z.trans (by linarith))
  calc _ ≤ k * V^12 * (2 * (V^59)⁻¹) := mul_le_mul_of_nonneg_left z' (by positivity)
    _ = 2 * k * (V^47)⁻¹ := by field_simp
    _ ≤ V * (V^47)⁻¹ := mul_le_mul_of_nonneg_right hV (by positivity)
    _ = (V^46)⁻¹ := by field_simp
    _ ≤ (V^40)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))

variable {D : Local} {b : SBas D} {ε μ : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T T' E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype T'] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ} {N : ℕ}

/-- volume condition: V₀ is chosen after everything except the volume -/
def Deep (c : Cst) (R₀ V₀ : ℝ) (d J N : ℕ) [NeZero d] [NeZero J] : Prop :=
  V₀ ≤ vol d J ∧ 60 * Real.log (vol d J) ≤ c.Rj R₀ N ^ c.ν

variable (b ε hor P d J c A R₀ N) in
/-- the scalar inputs at one point: `RQ.EarlierT`, the class `Pre5` at N on the retained model, and (C25) at N -/
structure Inputs : Prop where
  early : RQ.EarlierT b ε P hor d J c R₀ A N
  pre : FH.R6.CN.Pre5 (M := Mt P hor d J) (mGB d J) (okF b ε P hor d J c) (agrees (pmC d J P hor) (chosen 0 d J) agB) (CN.thin c A) R₀ N
      (pot (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).1) (fam (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).2)
  top : FH.HY.TopR (pmC d J P hor) (okF b ε P hor d J c) 0 (stage c R₀ (init b ε P hor d J c.κ) N).1
      c.r₀ (c.Rj R₀ (N-1)) c.Ccl c.ccl

theorem nn_le : Nn d ^ 40 ≤ vol d J ^ 40 := by
  have e : (Fintype.card (Pl d) : ℝ) = d^2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; push_cast; ring
  have v := vol_eq (d := d) (J := J)
  rw [e] at v
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
  have q : (0:ℝ) ≤ (d:ℝ)^2 := by positivity
  unfold Nn
  exact pow_le_pow_left₀ q (by rw [v]; nlinarith) 40

theorem nn_inv : (vol d J ^ 40)⁻¹ ≤ (Nn d ^ 40)⁻¹ := by
  have d0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  exact inv_anti₀ (by unfold Nn; positivity) nn_le

theorem probes_up {r : Readout J T} {B B' : ℝ} (hB : B ≤ B') (q : Interface.Probes b ε hor d J r ρ τ B) :
    Interface.Probes b ε hor d J r ρ τ B' :=
  ⟨q.one.trans hB,fun k I a h1 h2 => (q.read k I a h1 h2).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _)),
    q.readm,fun s a => (q.ord s a).trans hB,q.ordm,
    fun s v => (q.vert s v).trans (mul_le_mul_of_nonneg_right hB (by positivity)),q.vertm⟩

theorem zeff_nn : 0 ≤ Interface.Zeff b ε P hor d J c R₀ N := integral_nonneg fun _ => (Real.exp_pos _).le

/-- **The joint comparison**, for all numbers of readouts, with one threshold. -/
theorem joint {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) :
    ∃ R₁ V₀ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J],
      0 < ε → 3 * P.σ ≤ 1 → P.τ = D.τ → |P.μ| ≤ 1 → Even d → 4 ≤ d → ∀ N, 0 < N → Inputs b ε hor P d J c A R₀ N → Deep c R₀ V₀ d J N →
      ∀ (U T E : Type) [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
        (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ),
      (∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu) ρ τ B) →
      (∀ (w : U × T → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J), Junction.JetExact b ε μ P hor d J c R₀ ρ τ N w hw O) →
      Joint b ε μ hor P d J c R₀ ρ τ N (Nn d ^ 40)⁻¹ O U T := by
  obtain ⟨R₁,h1,H⟩ := stagesT hD c hc A B hA
  let k := (3 * Real.exp 1)^2 * (8*B)^4 * (24 * Real.exp 1 * 768) * Real.exp (FH.HY.Cm D.τ + 2)
  have k0 : 0 ≤ k := by positivity
  refine ⟨R₁,2*k,h1,?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ hμ hd h4 N hN i dp U T E _ _ _ _ ρ τ O hp hj w hw
  obtain ⟨h,_,o⟩ := H R₀ hR
  have lp : LProbes b ε hor d J (Readout.sample w hw) ρ τ B := ⟨hB,fun u => hp (fun t => w (u,t)) fun t => hw (u,t)⟩
  have q := (o ε b P hor d J e0 hσ hd h4 U T E _ ρ τ lp N hN i.early).at_ N le_rfl
  have r := restT hc hA (by rw [hτ]; exact hD.τpos.le) hμ lp q i.pre i.top
  rw [hj w hw]
  refine r.trans (mul_le_mul_of_nonneg_right ?_ zeff_nn)
  have V4 := vol4 (d := d) (J := J)
  have s := small_num k0 (by linarith) dp.1 (dp.2.trans q.decay)
  refine le_trans (le_of_eq ?_) (s.trans nn_inv)
  rw [hτ]; unfold KR; ring

variable (b ε μ hor P d J c R₀ N ρ τ) in
/-- the instances of the INPUT identity used for one tied family: any density times, without and with cuts to bins -/
def JTie (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J),
    Junction.JetExact b ε μ P hor d J c R₀ ρ τ N w hw O ∧
    ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I →
      Junction.JetExact b ε μ P hor d J c R₀ (cutO d ρ I) (cutV b ε hor d τ I) N w hw (cutM d O D I)

/-- **`sharp` (its comparison clause), `three` and `four` of `Request`**, with η = N^{-40}. -/
theorem locals {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (n : ℕ) (hA : 0 ≤ A) :
    ∃ R₁ V₀ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J],
      0 < ε → 3 * P.σ ≤ 1 → P.τ = D.τ → |P.μ| ≤ 1 → Even d → 4 ≤ d → ∀ N, 0 < N → Inputs b ε hor P d J c A R₀ N → Deep c R₀ V₀ d J N →
      ∀ (T T' E : Type) [Fintype T] [Fintype T'] [Fintype E] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
        (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ),
      Interface.Probes b ε hor d J r ρ τ B → Fintype.card T ≤ n → JTie b ε μ hor P d J c R₀ ρ τ N O →
      (∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
        (zex (model D ε μ d J u O) - Interface.effJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).mass ≤
          (Nn d ^ 40)⁻¹ * Interface.Zeff b ε P hor d J c R₀ N) ∧
      Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N (Nn d ^ 40)⁻¹ ∧ Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N (Nn d ^ 40)⁻¹ := by
  obtain ⟨R₁,V₀,h1,H⟩ := joint hD c hc A (max (max B n) 1) hA (le_max_right _ _)
  refine ⟨R₁,V₀,h1,?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ hμ hd h4 N hN i dp T T' E _ _ _ r ρ τ O hp hn hj
  have hB : max B (Fintype.card T) ≤ max (max B n) 1 := (max_le_max le_rfl (Nat.cast_le.2 hn)).trans (le_max_left _ _)
  have z : 0 ≤ (Nn d ^ 40)⁻¹ * Interface.Zeff b ε P hor d J c R₀ N := mul_nonneg (by unfold Nn; positivity) zeff_nn
  have K := H R₀ hR ε μ b P hor d J e0 hσ hτ hμ hd h4 N hN i dp
  refine ⟨sharp_of (K Unit T E ρ τ O (fun u hu => probes_up hB (sample_probes hp u hu)) fun w hw => (hj _ w hw).1),
    three_of z fun m I hI _ => ?_,four_of z fun m I hI _ => ?_⟩
  · exact K (Fin m) T (Fin m × E) _ _ _ (fun u hu => probes_up hB (cut_probes hp hI.meas hI.disj u hu)) fun w hw => (hj _ w hw).2 m I hI
  · exact K (Fin m × Fin m) T (Fin m × E) _ _ _ (fun u hu => probes_up hB (cut_probes hp hI.meas hI.disj u hu)) fun w hw => (hj _ w hw).2 m I hI

/-! ### group B of H.13 (modules C86*) -/
open FH.C86Q in
theorem noRead_eq (w : Empty → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J) : Readout.sample w hw = noRead J := by
  have : ∀ r r' : Readout J Empty, r = r' := by
    rintro ⟨a,_,_,_⟩ ⟨a',_,_,_⟩
    have e : a = a' := funext fun t => t.elim
    subst e; rfl
  exact this _ _

open FH.C86Q in
variable (b ε μ hor P d J c R₀ N) in
/-- INPUT, operator side: for every partition of the cell k an operator family O with the exact identity, whose exact jet has
the coefficients E -/
def JWin (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (k : ℕ) (X : HR.D84P.Responses d) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), HR.Path.Part n x δ → ∀ ch : Fin 3,
    ∃ O : ℝ → Fin n × Link d → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ,
      (∀ (S : Type) [Fintype S] (w : S → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J),
        Junction.JetExact b ε μ P hor d J c R₀ ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N w hw O) ∧
      let Z := zex (model D ε μ d J (fun t : Empty => t.elim) O)
      (ch = 2 → ∀ i, ∑ m, Z (one (m,i)) = (Interface.Zeff b ε P hor d J c R₀ N * X.one i : ℝ)) ∧
      ∀ (w : Link d → ℝ) (m : Fin n), ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) =
        (Interface.Zeff b ε P hor d J c R₀ N *
          (if ch = 2 then X.count w (x m) (x (m+1)) else X.signed (decide (ch = 0)) w (x m) (x (m+1))) : ℝ)

open FH.C86Q in
/-- **`C86Q.Exact`** with η = N^{-40}. The first two clauses of H.7 and the probe norm of the windows are asked for by name. -/
theorem exact_b {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ V₀ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J],
      0 < ε → 3 * P.σ ≤ 1 → P.τ = D.τ → |P.μ| ≤ 1 → Even d → 4 ≤ d → ∀ N, 0 < N → Inputs b ε hor P d J c A R₀ N → Deep c R₀ V₀ d J N →
      0 < Interface.Zeff b ε P hor d J c R₀ N → IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) →
      ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (k : ℕ) (X : HR.D84P.Responses d),
      (∀ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), HR.Path.Part n x δ → ∀ ch,
        Interface.Probes b ε hor d J (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) 8) →
      JWin b ε μ hor P d J c R₀ N q h₂ k X → FH.C86Q.Exact b ε hor d q h₂ P J c R₀ N k (Nn d ^ 40)⁻¹ X := by
  obtain ⟨R₁,V₀,h1,H⟩ := joint hD c hc A 8 hA (by norm_num)
  refine ⟨R₁,V₀,h1,?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ hμ hd h4 N hN i dp z pl q h₂ k X hp hj n x δ hx ch
  obtain ⟨O,j1,j2⟩ := hj n x δ hx ch
  refine ⟨_,⟨z,pl,?_⟩,j2⟩
  have K := sharp_of (H R₀ hR ε μ b P hor d J e0 hσ hτ hμ hd h4 N hN i dp Unit Empty (Fin n × Link d) _ _ O
    (fun u hu => by rw [noRead_eq u hu]; exact hp n x δ hx ch) fun w hw => j1 _ w hw) (fun t : Empty => t.elim) fun t => t.elim
  rw [noRead_eq] at K
  exact K
#print axioms joint
#print axioms locals
#print axioms exact_b
end FH.W13.L.Phys
