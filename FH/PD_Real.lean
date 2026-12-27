/-
FH.PD_Real: the doubled generator `Gen` (rotated Hamiltonian, tilts, slope, pins, skew field `s` real) has real entries in the occupation basis; so has its exponential (`Gen_tr`: the trace is real). Used for `ZexP`, which is defined as a real part. No axioms, no `sorry`.
-/
import FH.PA_Let
import FH.HX_TO
import FH.HX_Al
open Matrix FH.HI FH.HR FH.HX FH.HX.Pm FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section
variable {n : Type} [Fintype n] [DecidableEq n]
lemma Rz : Rl (0 : Matrix n n ℂ) := fun i j => by simp
lemma Rfcal {A : Matrix n n ℂ} (h : Rl A) (f : ℝ → ℝ) : Rl (HI.fcal A fun t => (f t : ℂ)) := by
  by_cases hA : Herm A
  swap
  · unfold HI.fcal; rw [dif_neg hA]; exact Rz
  have pr : ∀ (s : Finset ℝ) (a : ℝ), Rl (HI.fcal A fun t => ∏ b ∈ s, (((t - b) / (a - b) : ℝ) : ℂ)) := by
    intro s a; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; rw [fcal_one hA]; exact .one
    | insert b s hb ih =>
      simp only [Finset.prod_insert hb]
      rw [← fcal_mul hA]; refine .mul ?_ ih
      have e : (HI.fcal A fun t => (((t - b) / (a - b) : ℝ) : ℂ)) = (((a - b)⁻¹ : ℝ) : ℂ) • (A - (b:ℂ) • 1) := by
        calc _ = (((a - b)⁻¹ : ℝ) : ℂ) • (HI.fcal A (fun x => (x:ℂ)) - (b:ℂ) • HI.fcal A fun _ => 1) := by
              simp only [fcal_def hA]
              rw [← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm]; congr 2
              ext i j; by_cases hij : i = j
              · subst hij; simp; ring
              · simp [hij]
          _ = _ := by rw [fcal_id hA, fcal_one hA]
      rw [e]; exact .smul (.sub h (.smul .one _)) _
  classical
  set ev := Finset.univ.image (eE A hA)
  have e : HI.fcal A (fun t => (f t : ℂ)) = ∑ a ∈ ev, (f a : ℂ) • HI.fcal A fun t => ∏ b ∈ ev.erase a, (((t - b) / (a - b) : ℝ) : ℂ) := by
    simp only [fcal_def hA]; rw [Finset.sum_congr rfl fun a _ => (smul_mul_assoc (f a : ℂ) (eU A hA * _) (eU A hA)ᴴ).symm, ← Finset.sum_mul]; congr 1; rw [Finset.sum_congr rfl fun a _ => (mul_smul_comm (f a : ℂ) (eU A hA) _).symm, ← Finset.mul_sum]; congr 1
    ext i j; rw [Matrix.sum_apply]; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (eE A hA i)]
      · rw [Finset.prod_eq_one, mul_one]; intro b hb
        rw [div_self (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)]; simp
      · intro a _ ha; rw [Finset.prod_eq_zero (i := eE A hA i), mul_zero]
        · exact Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · simp
      · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
    · simp [hij]
  rw [e]; exact .sum _ fun a => .smul (pr _ _) _
lemma RE {A : Matrix n n ℂ} (h : Rl A) : Rl (E A) := by
  obtain ⟨X, hX⟩ := FH.AR.isExp_exists A 1
  have hX' : FH.A.IsExp A X := by simpa using hX
  have e : E A = X := by ext i j; have := FH.AR.isExp_eq hX i j; rw [one_smul] at this; exact this.symm
  rw [e]; intro i j
  have k := Pi.hasSum.1 (Pi.hasSum.1 hX' i) j
  refine (k.map (starRingEnd ℂ) Complex.continuous_conj).unique (k.congr_fun fun m => ?_)
  show (starRingEnd ℂ) (((m.factorial : ℂ)⁻¹ • A ^ m) i j) = _
  have q : Rl (((m.factorial : ℂ)⁻¹) • A ^ m) := by have := (h.pow m).smul ((m.factorial : ℝ)⁻¹); push_cast at this; exact this
  exact q i j
end
section S
variable {S : Type} [Fintype S] [DecidableEq S] {D : Local} (o : S → ℕ)
lemma Rdg {n : Type} [DecidableEq n] {d : n → ℂ} (h : ∀ i, (starRingEnd ℂ) (d i) = d i) : Rl (diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; rw [diagonal_apply_eq]; exact h i
  · rw [diagonal_apply_ne _ e, map_zero]
lemma Rpe {O : S → Matrix Loc Loc ℂ} (h : ∀ x, Rl (O x)) : Rl (prodEmb O) := fun i j => by
  unfold prodEmb; rw [map_prod]; exact Finset.prod_congr rfl fun x _ => h x _ _
lemma Remb {O : Matrix Loc Loc ℂ} (h : Rl O) (x : S) : Rl (HI.emb x O : Matrix (S → Loc) (S → Loc) ℂ) := by
  intro i j; rw [emb_entry]; split_ifs; exacts [h _ _, map_zero _]
lemma Rkb (v w : Loc → ℝ) : Rl (kb v w) := fun i j => by unfold kb; rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
lemma Rsgn (k : ℕ) : (starRingEnd ℂ) (sgn k) = sgn k := by unfold sgn; simp
lemma RcL (m : LMode) : Rl (cLoc m) := fun i j => by unfold cLoc; split_ifs; exacts [Rsgn _, map_zero _]
lemma RcO (x : S) (m : LMode) : Rl (cOp o x m) := by
  unfold cOp; refine .mul (Rdg fun s => ?_) (Remb (RcL m) x)
  rw [map_prod]; exact Finset.prod_congr rfl fun y _ => by split_ifs; exacts [Rsgn _, map_one _]
lemma Rnat (k : ℕ) {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : Rl A) : Rl ((k:ℂ) • A) := by have := h.smul (k:ℝ); push_cast at this; exact this
lemma RhR (x : S) : Rl (hRaw o x) := by
  unfold hRaw
  refine .add (.neg (.sum _ fun j => .sum _ fun σ => .add (.mul (RcO o x _).star (RcO o x _)) (Rl.star (.mul (RcO o x _).star (RcO o x _))))) ?_
  have := Rl.smul (Rl.sum Finset.univ fun j : ZMod 4 => (((RcO o x (j,true)).star.mul (RcO o x (j,true))).mul ((RcO o x (j,false)).star.mul (RcO o x (j,false))))) 2
  push_cast at this; exact this
lemma Rhx (x : S) : Rl (D.hx o x) := by
  unfold Local.hx
  refine .sub (.sub (RhR o x) (.smul .one _)) (.smul (Remb (Rdg fun s => ?_) x) _)
  rw [map_sub, Complex.conj_natCast]; congr 1; exact Complex.conj_ofNat 2
lemma RPX (X : Finset S) : Rl (D.PX X) := by
  unfold Local.PX; refine Rpe fun x => ?_
  split_ifs; exacts [(Rkb _ _).add (Rkb _ _), .one]
lemma RQX (X : Finset S) : Rl (D.QX X) := .sub .one (RPX X)
lemma RRX (X : Finset S) : Rl (D.RX o X) := by unfold Local.RX; exact Rfcal (.sum _ fun x => Rhx o x) fun t => t⁻¹
lemma RSX (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Rl A) : Rl (D.SX o X A) := by
  unfold Local.SX; exact .sub (.mul (.mul (RRX o X) h) (RPX X)) (.mul (.mul (RPX X) h) (RRX o X))
lemma Rof (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Rl A) : Rl (D.offX X A) := by
  unfold Local.offX; exact .add (.mul (.mul (RPX X) h) (RQX X)) (.mul (.mul (RQX X) h) (RPX X))
lemma RbF (x : S) : Rl (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) := Remb (Rkb _ _) x
lemma Rqq (x : S) : Rl (qq x : Matrix (S → Loc) (S → Loc) ℂ) := Remb (Rdg fun s => Complex.conj_ofReal _) x
lemma RWT (r : ℝ) (x y : S) (θ : ℝ) : Rl (WT o r x y θ) := by
  unfold WT
  have h := fun (i j : ZMod 4) (σ : Bool) => (RcO o x (i,σ)).star.mul (RcO o y (j,σ))
  exact .neg (.sum _ fun i => .sum _ fun j => .sum _ fun σ => .smul (.add (.smul (h i j σ) _) (.smul (h i j σ).star _)) _)
variable {I : Type} [Fintype I] (fs sn : I → S) (θ : I → ℝ)
lemma RgS1 (e : I) : Rl (gS1e D o fs sn θ e) := RSX o _ (RWT o _ _ _ _)
lemma RgB (e : I) : Rl (gB D o fs sn θ e) := by
  have := (Rof (D := D) (gs2 fs sn e) (RWT o D.r (fs e) (sn e) (θ e))).smul (1/2); push_cast at this
  exact .sub (RWT o _ _ _ _) this
lemma RgA2 (e e' : I) : Rl (gA2 D o fs sn θ e e') := .sub (.mul (RgS1 o _ _ _ _) (RgB o _ _ _ _)) (.mul (RgB o _ _ _ _) (RgS1 o _ _ _ _))
lemma Rit {n : Type} [Fintype n] [DecidableEq n] {c : Prop} [Decidable c] {A B : Matrix n n ℂ} (h : Rl A) (h' : Rl B) : Rl (if c then A else B) := by split_ifs <;> assumption
lemma RgH (ε : ℝ) : Rl (gH D o fs sn θ ε) := by
  have s1 : Rl (gS1 D o fs sn θ) := .sum _ fun e => RgS1 o _ _ _ _
  have s2 : Rl (gS2 D o fs sn θ) := .sum _ fun e => .sum _ fun e' => Rit (RSX o _ (RgA2 o _ _ _ _ _)) Rz
  unfold gH gU gV gHel gPhi
  exact .smul (.sub (.mul (.mul (.mul (RE (s2.smul _)) (RE (s1.smul _))) (.add (.sum _ fun x => Rhx o x) (.smul (.sum _ fun e => RWT o _ _ _ _) _))) (.mul (RE (s1.smul _).neg) (RE (s2.smul _).neg)))
    (.smul (.sum _ fun e => .add (.smul .one _) (.smul (.add (Rqq _) (Rqq _)) _)) _)) _
end S
section G
variable {C : Type} [Fintype C] [DecidableEq C]
lemma Rl1 {A : Matrix C C ℂ} (h : Rl A) : Rl (l1 A) := fun i j => by unfold l1; rw [kroneckerMap_apply, map_mul, h, Rl.one]
lemma Rl2 {A : Matrix C C ℂ} (h : Rl A) : Rl (l2 A) := fun i j => by unfold l2; rw [kroneckerMap_apply, map_mul, h, Rl.one]
/-- **real entries of the doubled generator** -/
theorem RGen (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g : ℝ) : Rl (Gen D ε μ s y g) := by
  have c : ∀ x y : s.V, Rl (Cxy D x y) := fun x y => .add (.mul (Rl1 (RbF x)).star (Rl2 (RbF y))) (.mul (Rl2 (RbF x)).star (Rl1 (RbF y)))
  have k : Rl (FH.P.KP D ε μ s y g) := .add (.add (.neg (RgH _ _ _ _ _)) (.smul (.sum _ fun x => Rqq x) _)) (.smul (.sum _ fun x => .add (RbF x) (RbF x).star) _)
  exact .add (.add (Rl1 k) (Rl2 k)) (.smul (.sum _ fun e => Rit (.sub (.smul (c _ _) _) (.smul (c _ _).star _)) Rz) _)
/-- the trace in `ZexP` is real -/
theorem Gen_tr (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g t : ℝ) : (((E ((t : ℂ) • Gen D ε μ s y g)).trace.re : ℝ) : ℂ) = (E ((t : ℂ) • Gen D ε μ s y g)).trace := by
  refine Complex.conj_eq_iff_re.1 ?_
  unfold Matrix.trace; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => RE ((RGen D ε μ s y g).smul t) i i
end G
end FH.PD
#print axioms FH.PD.Gen_tr
