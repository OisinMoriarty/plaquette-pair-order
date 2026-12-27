/-
FH.PD_Evt: **(a) EVENT EXPANSION of the exact trace with infinitely many letters** (first half of the proof of A.7), for the true letters of FH.PA_Let on the even torus, every real field:
`zexp_marked`: `ZexP = e^{-vνV} ∫_{valid} (∏ g-factors of pins) · swF₀(ω) · WP(ω) d ref`, absolutely convergent. `swA` = `swF` of FH.PA_F0 with the sign (A19) of the WHOLE configuration (connected or not); `WP` = ordinary evolution (moves, pins on successes, slope on successes) through the ports.
The Duhamel series is taken about the ordinary evolution, not about `e^{-βA}`: the ordinary moves are resummed. No axioms, no `sorry`.
-/
import FH.PD_Eva
import FH.PD_Real
import FH.PD_Stmt
import FH.PC_A5c
open MeasureTheory Matrix FH.AR FH.HI FH.HR FH.HX FH.PA FH.P FH.HX.Pm
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section ex
variable {K : Type} [Fintype K] [DecidableEq K]
lemma isE (A : Matrix K K ℂ) : FH.A.IsExp A (E A) := by
  obtain ⟨X, hX⟩ := isExp_exists A 1
  have hX' : FH.A.IsExp A X := by simpa using hX
  have e : E A = X := by ext i j; have := isExp_eq hX i j; rw [one_smul] at this; exact this.symm
  rw [e]; exact hX'
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
lemma E_add {A B : Matrix K K ℂ} (h : Commute A B) : E (A + B) = E A * E B := NormedSpace.exp_add_of_commute h
lemma E_diag (a : K → ℝ) (s : ℝ) : E ((s:ℂ) • -(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ) = diagonal fun k => (Real.exp (-(s * a k)) : ℂ) := by
  ext β α
  have h : E ((s:ℂ) • -(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ) β α = U (-(diagonal fun k => (a k : ℂ)) : Matrix K K ℂ) s β α := isExp_eq (isE _) β α
  rw [h, U_diag]
  by_cases e : β = α
  · subst e; rw [if_pos rfl, diagonal_apply_eq]; congr 2; ring
  · rw [if_neg e, diagonal_apply_ne _ e]
end ex
section blk
variable {K R : Type} [Fintype K] [DecidableEq K] [DecidableEq R] (m : K → R)
/-- block diagonal with respect to `m` -/
def Bk (A : Matrix K K ℂ) : Prop := ∀ β α, A β α ≠ 0 → m β = m α
variable {m}
lemma Bk.mul {A B : Matrix K K ℂ} (h : Bk m A) (h' : Bk m B) : Bk m (A * B) := fun β α q => by
  obtain ⟨γ, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero (q : (∑ γ, A β γ * B γ α) ≠ 0)
  exact (h _ _ (left_ne_zero_of_mul k)).trans (h' _ _ (right_ne_zero_of_mul k))
lemma Bk.one : Bk m (1 : Matrix K K ℂ) := fun β α q => by by_contra k; exact q (one_apply_ne fun e => k (e ▸ rfl))
lemma Bk.add {A B : Matrix K K ℂ} (h : Bk m A) (h' : Bk m B) : Bk m (A + B) := fun β α q => by
  by_contra k; exact q (by rw [Matrix.add_apply, not_not.1 (mt (h β α) k), not_not.1 (mt (h' β α) k), add_zero])
lemma Bk.smul {A : Matrix K K ℂ} (h : Bk m A) (c : ℂ) : Bk m (c • A) := fun β α q => h β α (right_ne_zero_of_mul (a := c) q)
lemma Bk.dg (f : K → ℂ) : Bk m (diagonal f) := fun β α q => by by_contra k; exact q (diagonal_apply_ne _ fun e => k (e ▸ rfl))
lemma Bk.E {A : Matrix K K ℂ} (h : Bk m A) : Bk m (E A) := fun β α q => by
  by_contra k; apply q
  have p : ∀ n : ℕ, (A ^ n) β α = 0 := fun n => by
    have : Bk m (A ^ n) := by
      induction n with
      | zero => rw [pow_zero]; exact .one
      | succ n ih => rw [pow_succ]; exact ih.mul h
    exact not_not.1 (mt (this β α) k)
  refine (Pi.hasSum.1 (Pi.hasSum.1 (isE A) β) α).unique ?_
  have : (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • A ^ n) β α) = fun _ => 0 := by funext n; rw [Matrix.smul_apply, p, smul_zero]
  rw [this]; exact hasSum_zero
lemma Bk.comm {A : Matrix K K ℂ} (h : Bk m A) (f : R → ℂ) : Commute A (diagonal fun k => f (m k)) := by
  ext β α; rw [mul_diagonal, diagonal_mul]
  by_cases q : A β α = 0
  · rw [q]; ring
  · rw [h β α q]; ring
end blk
section
variable {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
local notation "𝐘" => Ysy b ε hor d
/-- the letters times `τ`, with their field factors and the factor `g` of a pin -/
def Mfy (y : FHG.Fld) (g : ℝ) (l : (𝐘).ι) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := ((D.τ : ℂ) * ((if Lt.src l = 0 then 1 else (g:ℂ)) * Lt.fy (FH.W.cx y) l)) • sit b (FHG.tor d) (Lt.mat D ε hor l)
/-- the ordinary generator, rescaled time -/
def Gor (μ : ℝ) (y : FHG.Fld) (g : ℝ) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ :=
  (diagonal fun α => ((∑ x, if b.succ (α x) then (D.τ * μ + y.v) * b.q (α x) else 0 : ℝ) : ℂ)) + (D.τ : ℂ) • Og b (FHG.tor d) y g
/-- rate of the failed labels: energy, minus slope and field on their charge -/
def rf (μ : ℝ) (y : FHG.Fld) (η : Sl d → Option b.Λ) : ℝ := ∑ x, (η x).elim 0 fun l => D.τ * (b.en l / (D.aStar * ε ^ 2)) - (D.τ * μ + y.v) * b.q l
include hD in
lemma Og_Bk (hev : Even d) (hd : 4 ≤ d) (y : FHG.Fld) (g : ℝ) : Bk (fun α : Sl d → b.Λ => (mk (Y := 𝐘) α)) (Og b (FHG.tor d) y g) := fun β α q => by
  classical
  have ok : (FHG.tor d).Ok := by unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor d).per = true from rfl)]; exact ⟨hev, hev, hd, hd⟩
  have ms : ∀ l, b.succ l = true → mask (Y := 𝐘) l = none := fun l h => if_pos h
  rw [FH.PC.Og_entry b _ hD (gr_ok ok).ne y g β α] at q
  by_contra k; apply q
  rw [Finset.sum_eq_zero fun e _ => if_neg fun h => k ?_, Finset.sum_eq_zero fun x _ => if_neg fun h => k ?_, add_zero]
  · funext z; by_cases hz : z = x
    · subst hz; exact (ms _ h.1.1).trans (ms _ h.1.2).symm
    · exact congrArg mask (h.2.1 z hz)
  · funext z; by_cases hz : z ∈ PA.Xe (FHG.tor d) e
    · exact (ms _ (h.1.1 z hz)).trans (ms _ (h.1.2 z hz)).symm
    · exact congrArg mask (h.2 z hz)
include hD in
lemma Gor_Bk (hev : Even d) (hd : 4 ≤ d) (μ : ℝ) (y : FHG.Fld) (g : ℝ) : Bk (fun α : Sl d → b.Λ => (mk (Y := 𝐘) α)) (Gor b d μ y g) := (Bk.dg _).add ((Og_Bk hD b ε hor d hev hd y g).smul _)
/-- diagonal part = successes + failures -/
lemma Dg_split (hD : D.Good) (μ : ℝ) (y : FHG.Fld) (g : ℝ) : (D.τ : ℂ) • (Dg b ε μ (FHG.tor d) y + Og b (FHG.tor d) y g) = Gor b d μ y g + -(diagonal fun α : Sl d → b.Λ => (rf b ε d μ y (mk (Y := 𝐘) α) : ℂ)) := by
  have t0 := hD.τpos.ne'
  have e : (D.τ : ℂ) • Dg b ε μ (FHG.tor d) y = (diagonal fun α : Sl d → b.Λ => ((∑ x, if b.succ (α x) then (D.τ * μ + y.v) * b.q (α x) else 0 : ℝ) : ℂ)) + -(diagonal fun α : Sl d → b.Λ => (rf b ε d μ y (mk (Y := 𝐘) α) : ℂ)) := by
    unfold Dg; ext β α; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply]
    by_cases ba : β = α
    swap
    · simp only [diagonal_apply_ne _ ba]; simp
    subst ba; simp only [diagonal_apply_eq]; rename_i β; revert β; intro α
    show (D.τ : ℂ) * _ = _ + -_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add]; congr 1
    unfold rf; rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = _ + -((if b.succ (α x) = true then none else some (α x) : Option b.Λ).elim 0 _)
    by_cases h : b.succ (α x) = true
    · rw [if_pos h, if_pos h]
      obtain ⟨a, ha⟩ := of_decide_eq_true h
      rw [← ha, b.en0]; simp only [Option.elim]; field_simp; ring
    · rw [if_neg h, if_neg h]; simp only [Option.elim]; field_simp; ring
  unfold Gor; rw [smul_add, e, add_right_comm]; rfl
/-- signed weight with the sign of the whole configuration, fields real: `swF` of FH.PA_F0 -/
def gP (g : ℝ) (ω : (𝐘).Ω) : ℂ := ∏ k, if Lt.src (ω.1.2.1 k).1 = 0 then 1 else (g:ℂ)
variable (P : Params) (J : ℕ) [NeZero J]
/-- ordinary evolution -/
def Vor (μ : ℝ) (y : FHG.Fld) (g : ℝ) (s : ℝ) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := E ((s : ℂ) • Gor b d μ y g)
/-- the decay of `swF` with the slope is `exp(-∫ r)` -/
lemma dec_exp (hτ : P.τ = D.τ) (y : FHG.Fld) (ω : (𝐘).Ω) (v : Valid true ω) : (Real.exp (-∫ s in (0:ℝ)..J, rf b ε d P.μ y (stt ω s)) : ℂ) =
    Complex.exp (-(∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l : ℝ) + FH.W.cx y 2 * qin b ε hor d J ω) := by
  have fl : ∀ s x l, stt ω s x = some l → b.succ l = false := fun s x l h => FH.PC.A8.stk_fail v _ x l h
  have e3 : FH.W.cx y 2 = (y.v : ℂ) := rfl
  have i1 := FH.PC.A8.nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => ∑ x, (η x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l) 0 J
  have i2 := FH.PC.A8.nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => y.v * ∑ x, (η x).elim 0 fun l => b.q l) 0 J
  have key : (∫ s in (0:ℝ)..J, rf b ε d P.μ y (stt ω s)) = (∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l) - y.v * ∫ t in (0:ℝ)..J, ∑ x, (stt ω t x).elim 0 fun l => b.q l := by
    rw [← intervalIntegral.integral_const_mul]
    refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_) (intervalIntegral.integral_sub i1 i2)
    show rf b ε d P.μ y (stt ω s) = (∑ x, (stt ω s x).elim 0 fun l => (𝐘).en l + 6 * ysF - P.τ * P.μ * b.q l) - y.v * ∑ x, (stt ω s x).elim 0 fun l => b.q l
    unfold rf; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h : stt ω s x with
    | none => simp
    | some l =>
      have q := fl s x l h
      show _ = (if b.succ l then 0 else D.τ * (b.en l / (D.aStar * ε ^ 2)) - 6 * ysF) + 6 * ysF - P.τ * P.μ * b.q l - y.v * b.q l
      rw [if_neg (by simp [q]), hτ]; show D.τ * (b.en l / (D.aStar * ε ^ 2)) - (D.τ * P.μ + y.v) * b.q l = _; ring
  rw [e3, key, Complex.ofReal_exp]; unfold qin; congr 1; push_cast; ring
/-- trace of the generator in the site basis -/
lemma tr_site (y : FHG.Fld) (g : ℝ) : (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g))).trace = (((E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g))).trace.re : ℝ) : ℂ) := by
  have u : ∀ N : M2 (FHG.tor d), (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) N)).trace = (E (((D.τ * J : ℝ) : ℂ) • N)).trace := fun N => by
    have : ((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) N = Um b _ * (((D.τ * J : ℝ) : ℂ) • N) * (Um b _)ᴴ := by unfold sit; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [this]; exact tr_unit (Um1 b _) (Um2 b _) _
  rw [u]; exact (Gen_tr D ε P.μ (FHG.tor d) y g (D.τ * J)).symm
open Classical in
def Ia (y : FHG.Fld) (g : ℝ) (ω : (𝐘).Ω) : ℂ := if Valid true ω then swF b ε P hor d J (FH.W.cx y) ω * (gP b ε hor d g ω * WP (Y := 𝐘) (Vor b d P.μ y g) J ω) else 0
section pieces
variable (y : FHG.Fld) (g : ℝ)
/-- the unperturbed generator -/
def A0 (μ : ℝ) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := (D.τ : ℂ) • (Dg b ε μ (FHG.tor d) y + Og b (FHG.tor d) y g)
/-- sum of the letters -/
def B0 (μ : ℝ) : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ := (D.τ : ℂ) • (sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g) - Dg b ε μ (FHG.tor d) y - Og b (FHG.tor d) y g)
include hD in
lemma hB0 (hε : 0 < ε) (hd : 4 ≤ d) (hy : y.hor = hor) (μ : ℝ) (β α : Sl d → b.Λ) : HasSum (fun l : (𝐘).ι => Mfy b ε hor d y g l β α) (B0 b ε d y g μ β α) := by
  subst hy
  have hs16 := FH.PB.A16_all hD b hε μ hd y g
  have := (Pi.hasSum.1 (Pi.hasSum.1 hs16 β) α).mul_left (D.τ : ℂ)
  refine this.congr_fun fun l => ?_
  show ((D.τ : ℂ) * ((if Lt.src l = 0 then 1 else (g:ℂ)) * Lt.fy (FH.W.cx y) l)) * sit b (FHG.tor d) (Lt.mat D ε y.hor l) β α = (D.τ : ℂ) * (((if Lt.src l = 0 then 1 else (g:ℂ)) * Lt.fy (FH.W.cx y) l) * sit b (FHG.tor d) (Lt.mat D ε y.hor l) β α)
  exact mul_assoc _ _ _
include hD in
lemma h00 (l : (𝐘).ι) (β α : Sl d → b.Λ) (q : Mfy b ε hor d y g l β α ≠ 0) : ∀ x, x ∉ (𝐘).X l → β x = α x := by
  by_contra k
  exact (right_ne_zero_of_mul (a := (D.τ : ℂ) * ((if Lt.src l = 0 then 1 else (g:ℂ)) * Lt.fy (FH.W.cx y) l)) q) ((FH.PC.A6S_of hD b ε hor d l β α).trans (if_neg k))
include hD in
lemma h190 : H19 (Y := 𝐘) (Mfy b ε hor d y g) := fun l β α => by
  show _ * sit b (FHG.tor d) (Lt.mat D ε hor l) β α = _
  rw [FH.PC.A6S_of hD b ε hor d l β α]
  by_cases k : ∀ x, x ∉ Lt.X D l → β x = α x
  · rw [if_pos k, if_pos (show ∀ x, x ∉ (𝐘).X l → β x = α x from k)]; exact mul_left_comm _ _ _
  · rw [if_neg k, if_neg (show ¬ ∀ x, x ∉ (𝐘).X l → β x = α x from k), mul_zero]
include hD in
lemma hk0 (hev : Even d) (hd : 4 ≤ d) (μ : ℝ) : Keep (Y := 𝐘) (Vor b d μ y g) := fun s β α q => ((Gor_Bk hD b ε hor d hev hd μ y g).smul _).E β α q
include hD in
lemma hV0 (hev : Even d) (hd : 4 ≤ d) (μ : ℝ) (s : ℝ) (β α : Sl d → b.Λ) : E ((s:ℂ) • A0 b ε d y g μ) β α = (Real.exp (-(s * rf b ε d μ y (mk (Y := 𝐘) α))) : ℂ) * Vor b d μ y g s β α := by
  have e : (s:ℂ) • A0 b ε d y g μ = (s:ℂ) • Gor b d μ y g + (s:ℂ) • -(diagonal fun α : Sl d → b.Λ => (rf b ε d μ y (mk (Y := 𝐘) α) : ℂ)) := by unfold A0; rw [Dg_split b ε hor d hD, smul_add]
  have cm : Commute ((s:ℂ) • Gor b d μ y g) ((s:ℂ) • -(diagonal fun α : Sl d → b.Λ => (rf b ε d μ y (mk (Y := 𝐘) α) : ℂ))) :=
    (((Gor_Bk hD b ε hor d hev hd μ y g).comm fun η => (rf b ε d μ y η : ℂ)).neg_right.smul_right _).smul_left _
  rw [e, E_add cm, E_diag, mul_diagonal, mul_comm]; rfl
lemma hX0 (μ : ℝ) : FH.A.IsExp (((J:ℝ):ℂ) • (A0 b ε d y g μ + B0 b ε d y g μ)) (E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g))) := by
  have : ((J:ℝ):ℂ) • (A0 b ε d y g μ + B0 b ε d y g μ) = ((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g) := by
    unfold A0 B0; rw [← smul_add, smul_smul]; push_cast; rw [mul_comm (J:ℂ)]; congr 1
    rw [sub_sub]; exact add_sub_cancel _ _
  rw [this]; exact isE _
lemma prodM (ω : (𝐘).Ω) : (∏ k, AR.sg (sgnv ω k) * Mfy b ε hor d y g (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1) =
    (∏ k, AR.sg (sgnv ω k) * ((D.τ : ℂ) * Lt.fy (FH.W.cx y) (ω.1.2.1 k).1 * sit b (FHG.tor d) (Lt.mat D ε hor (ω.1.2.1 k).1) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1)) * gP b ε hor d g ω := by
  unfold gP; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ => ?_
  generalize AR.sg (sgnv ω k) = a
  show a * (((D.τ : ℂ) * ((if Lt.src (ω.1.2.1 k).1 = 0 then 1 else (g:ℂ)) * Lt.fy (FH.W.cx y) (ω.1.2.1 k).1)) * sit b (FHG.tor d) (Lt.mat D ε hor (ω.1.2.1 k).1) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1) = _
  ring
include hD in
lemma Tw_Ia (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (ω : (𝐘).Ω) (hω : ω.2 ∈ Simp ω.1.1 J) :
    Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g P.μ)) (Mfy b ε hor d y g) J ω = Ia b ε hor d P J y g ω := by
  classical
  rw [Tw_eq (Y := 𝐘) (r := rf b ε d P.μ y) (hk0 hD b ε hor d y g hev hd P.μ) (hV0 hD b ε hor d y g hev hd P.μ) (h190 hD b ε hor d y g) (Nat.cast_nonneg _) ω hω]
  unfold Ia
  by_cases v : Valid true ω
  swap
  · rw [if_neg v, if_neg v]
  rw [if_pos v, if_pos v, prodM, dec_exp b ε hor d P J hτ y ω v]; unfold swF; ring
lemma tr_abs {V : ℝ → Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ} {A B X : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ} {Mf : (𝐘).ι → Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ} {t : ℝ}
    (hV : ∀ s : ℝ, FH.A.IsExp ((s:ℂ) • A) (V s)) (h0 : ∀ l β α, Mf l β α ≠ 0 → ∀ x, x ∉ (𝐘).X l → β x = α x) (hs : ∀ β α, Summable fun l => ‖Mf l β α‖) (hB : ∀ β α, HasSum (fun l => Mf l β α) (B β α)) (ht : 0 ≤ t)
    (hX : FH.A.IsExp ((t:ℂ) • (A + B)) X) : Integrable (Tw (Y := 𝐘) V Mf t) ((𝐘).ref t) ∧ ∫ ω, Tw (Y := 𝐘) V Mf t ω ∂(𝐘).ref t = X.trace :=
  trace_ref (Y := 𝐘) hV h0 hs hB ht hX
include hD in
lemma t1 (μ : ℝ) (hε : 0 < ε) (hd : 4 ≤ d) (hy : y.hor = hor) : ∀ β α, Summable fun l : (𝐘).ι => ‖Mfy b ε hor d y g l β α‖ := fun β α => (hB0 hD b ε hor d y g hε hd hy μ β α).summable.norm
lemma t2 (μ : ℝ) : ∀ s : ℝ, FH.A.IsExp ((s:ℂ) • A0 b ε d y g μ) (E ((s:ℂ) • A0 b ε d y g μ)) := fun s => isE _
include hD in
lemma t3 (μ : ℝ) (hε : 0 < ε) (hd : 4 ≤ d) (hy : y.hor = hor) {X : Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ} (hX : FH.A.IsExp (((J:ℝ):ℂ) • (A0 b ε d y g μ + B0 b ε d y g μ)) X) :
    Integrable (Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g μ)) (Mfy b ε hor d y g) J) ((𝐘).ref J) ∧
    ∫ ω, Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g μ)) (Mfy b ε hor d y g) J ω ∂(𝐘).ref J = X.trace := tr_abs b ε hor d (V := fun s => E ((s:ℂ) • A0 b ε d y g μ)) (Mf := Mfy b ε hor d y g) (t := (J:ℝ)) (t2 b ε d y g μ) (h00 hD b ε hor d y g) (t1 hD b ε hor d y g μ hε hd hy) (hB0 hD b ε hor d y g hε hd hy μ) (Nat.cast_nonneg J) hX
lemma E_inst {n : Type} (f1 f2 : Fintype n) (d1 d2 : DecidableEq n) (A : Matrix n n ℂ) : @Matrix.trace n ℂ f1 _ (@E n f1 d1 A) = @Matrix.trace n ℂ f2 _ (@E n f2 d2 A) := by
  obtain rfl := Subsingleton.elim f1 f2; obtain rfl := Subsingleton.elim d1 d2; rfl
include hD in
lemma tr0 (hε : 0 < ε) (hd : 4 ≤ d) (hy : y.hor = hor) : Integrable (Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g P.μ)) (Mfy b ε hor d y g) J) ((𝐘).ref J) ∧
    ∫ ω, Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g P.μ)) (Mfy b ε hor d y g) J ω ∂(𝐘).ref J = (((E (((D.τ * J : ℝ) : ℂ) • sit b (FHG.tor d) (Gen D ε P.μ (FHG.tor d) y g))).trace.re : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := t3 hD b ε hor d J y g P.μ hε hd hy (hX0 b ε d J y g P.μ)
  exact ⟨h1, h2.trans ((E_inst _ _ _ _ _).trans (tr_site b ε d P J y g))⟩
end pieces
include hD in
/-- **(a)** -/
theorem zexp_marked (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (y : FHG.Fld) (hy : y.hor = hor) (g : ℝ) :
    Integrable (Ia b ε hor d P J y g) ((𝐘).ref J) ∧
    ((ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) = (Real.exp (-(y.v * P.ν * FHG.tvol d J)) : ℂ) * ∫ ω, Ia b ε hor d P J y g ω ∂(𝐘).ref J := by
  classical
  obtain ⟨i1, i2⟩ := tr0 hD b ε hor d P J y g hε hd hy
  have ae : ∀ᵐ ω ∂(𝐘).ref J, Tw (Y := 𝐘) (fun s => E ((s:ℂ) • A0 b ε d y g P.μ)) (Mfy b ε hor d y g) J ω = Ia b ε hor d P J y g ω := by
    have ms := FH.PC.ref_simp 𝐘 (J:ℝ)
    filter_upwards [ms] with ω hω using Tw_Ia hD b ε hor d P J y g hev hd hτ ω hω
  refine ⟨i1.congr ae, ?_⟩
  rw [← integral_congr_ae ae, i2, ZexP_site b, Complex.ofReal_mul]
end
end FH.PD
#print axioms FH.PD.zexp_marked
