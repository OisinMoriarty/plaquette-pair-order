/-
FH.HX_SD: the link `TieS` can be satisfied. In the occupation basis `Ĥ, Q, S, b_x, q_x` are real matrices, for every plaquette `D`; so the data `modelOf D` with these
matrices as layers satisfy `Model.Ok` and `TieS D (modelOf D) 0`. Together with Lemma A.1 (FH.HX_RA: a good plaquette exists) the pair `(D, M)` exists.
-/
import FH.HX_SC
import FH.HX_RA

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section real
variable {n : Type} [Fintype n] [DecidableEq n]
/-- entrywise conjugate -/
def cjr (A : Matrix n n ℂ) : Matrix n n ℂ := A.map (starRingEnd ℂ)
lemma cjr_mul (A B : Matrix n n ℂ) : cjr (A * B) = cjr A * cjr B := by ext i j; simp [cjr, Matrix.mul_apply]
lemma cjr_T (A : Matrix n n ℂ) : cjr Aᴴ = (cjr A)ᴴ := by ext i j; simp [cjr, conjTranspose_apply]
lemma cjr_one : cjr (1 : Matrix n n ℂ) = 1 := by ext i j; by_cases h : i = j <;> simp [cjr, one_apply, h]
lemma cjr_smul (c : ℂ) (A : Matrix n n ℂ) : cjr (c • A) = (starRingEnd ℂ c) • cjr A := by ext i j; simp [cjr]
lemma cjr_dg (d : n → ℂ) : cjr (diagonal d) = diagonal fun i => starRingEnd ℂ (d i) := by ext i j; by_cases h : i = j <;> simp [cjr, h, diagonal]
lemma RM_iff {A : Matrix n n ℂ} : RM A ↔ cjr A = A := ⟨fun h => by ext i j; exact h i j, fun h i j => congrFun (congrFun h i) j⟩
/-- functional calculus from any diagonalisation -/
lemma fcal_of_dg {V : Matrix n n ℂ} (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) (e : n → ℝ) (f : ℝ → ℂ) :
    HI.fcal (V * diagonal (fun i => (e i : ℂ)) * Vᴴ) f = V * diagonal (fun i => f (e i)) * Vᴴ := by
  have hD : Herm (diagonal fun i => (e i : ℂ)) := herm_diag e
  have hB : Herm (V * diagonal (fun i => (e i : ℂ)) * Vᴴ) := by
    show (_)ᴴ = _; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, show (diagonal fun i => (e i : ℂ))ᴴ = _ from hD, mul_assoc]
  have t := fcal_tw (W := V) hD hB (by rw [mul_assoc, h1, mul_one]) f
  rw [fcal_diag] at t; rw [t]; exact (Matrix.mul_assoc _ _ _).trans ((congrArg _ h2).trans (Matrix.mul_one _)) |>.symm
/-- conjugation of the functional calculus -/
lemma cjr_fcal {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) : cjr (HI.fcal A f) = HI.fcal (cjr A) fun x => starRingEnd ℂ (f x) := by
  have h1 : (cjr (eU A hA))ᴴ * cjr (eU A hA) = 1 := by rw [← cjr_T, ← cjr_mul, eU_mul', cjr_one]
  have h2 : cjr (eU A hA) * (cjr (eU A hA))ᴴ = 1 := by rw [← cjr_T, ← cjr_mul, eU_mul, cjr_one]
  have e : cjr A = cjr (eU A hA) * diagonal (fun i => (eE A hA i : ℂ)) * (cjr (eU A hA))ᴴ := by
    conv_lhs => rw [eU_spec A hA]
    rw [cjr_mul, cjr_mul, cjr_T, cjr_dg]; simp only [Complex.conj_ofReal]
  rw [e, fcal_of_dg h1 h2, fcal_def hA, cjr_mul, cjr_mul, cjr_T, cjr_dg]
lemma fcal_neg {A : Matrix n n ℂ} (hA : Herm A) (f : ℝ → ℂ) : HI.fcal (-A) f = HI.fcal A fun x => f (-x) := by
  have e : -A = eU A hA * diagonal (fun i => ((-eE A hA i : ℝ) : ℂ)) * (eU A hA)ᴴ := by
    conv_lhs => rw [eU_spec A hA]
    rw [← neg_mul, ← mul_neg]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [e, fcal_of_dg (eU_mul' A hA) (eU_mul A hA), fcal_def hA]
lemma RM.fc {A : Matrix n n ℂ} (h : RM A) (f : ℝ → ℝ) : RM (HI.fcal A fun x => (f x : ℂ)) := by
  by_cases hA : Herm A
  · rw [RM_iff, cjr_fcal hA, RM_iff.mp h]; simp only [Complex.conj_ofReal]
  · intro i j; simp [HI.fcal, hA]
/-- `e^S` is real for real `S` -/
lemma RM.ue {S : Matrix n n ℂ} (h : RM S) : RM (uexp S) := by
  unfold uexp
  by_cases hA : Herm (-Complex.I • S)
  · rw [RM_iff, cjr_fcal hA, cjr_smul, RM_iff.mp h, map_neg, Complex.conj_I, show -(-Complex.I) • S = -(-Complex.I • S) by rw [neg_smul], fcal_neg hA]
    congr 1; funext x; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
  · intro i j; unfold HI.fcal; rw [dif_neg hA]; simp
lemma RM.st {A : Matrix n n ℂ} (h : RM A) : RM Aᴴ := fun s t => by rw [conjTranspose_apply, Complex.star_def, h, h]
lemma RM.one : RM (1 : Matrix n n ℂ) := RM_iff.mpr cjr_one
lemma RM.rs (c : ℝ) {A : Matrix n n ℂ} (h : RM A) : RM ((c:ℂ) • A) := RM.smul (Complex.conj_ofReal c) h
lemma RM.dg (d : n → ℝ) : RM (diagonal fun i => (d i : ℂ)) := RM_iff.mpr (by rw [cjr_dg]; simp only [Complex.conj_ofReal])
/-- real part, as a real matrix -/
def rpt (A : Matrix n n ℂ) : Matrix n n ℝ := A.map Complex.re
lemma cx_rpt {A : Matrix n n ℂ} (h : RM A) : cx (rpt A) = A := by ext i j; exact Complex.conj_eq_iff_re.mp (h i j)
end real

section loc
variable (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ)
lemma RM.sm {n ι : Type} [Fintype n] (S : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i ∈ S, RM (A i)) : RM (∑ i ∈ S, A i) := fun s t => by
  rw [Matrix.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi s t
lemma prodEmb_RM {A : S → Matrix Loc Loc ℂ} (h : ∀ x, RM (A x)) : RM (prodEmb A) := fun s t => by
  unfold prodEmb; rw [map_prod]; exact Finset.prod_congr rfl fun x _ => h x _ _
lemma emb_RM (x : S) {A : Matrix Loc Loc ℂ} (h : RM A) : RM (emb x A) := by
  unfold emb; exact prodEmb_RM fun y => by by_cases k : y = x <;> simp only [k, if_true, if_false]; exacts [h, RM.one]
lemma kb_RM (v w : Loc → ℝ) : RM (kb v w) := fun s t => by unfold kb; rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
lemma hRaw_RM (x : S) : RM (hRaw o x) := by
  have hop : ∀ m k, RM ((cOp o x m)ᴴ * cOp o x k) := fun m k => (cOp_RM _ _ _).st.mul (cOp_RM _ _ _)
  unfold hRaw
  have a := RM.rs (-1) (RM.sum Finset.univ fun j : ZMod 4 => RM.sum Finset.univ fun σ : Bool => (hop (j,σ) (j+1,σ)).add (hop (j,σ) (j+1,σ)).st)
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at a
  exact a.add (RM.smul (Complex.conj_ofNat 2) (RM.sum _ fun j => (hop _ _).mul (hop _ _)))
lemma Wop_RM (r : ℝ) (x y : S) : RM (Wop o r x y) := by
  have hop : ∀ m k, RM ((cOp o x m)ᴴ * cOp o y k) := fun m k => (cOp_RM _ _ _).st.mul (cOp_RM _ _ _)
  unfold Wop
  have a := RM.rs (-1) (RM.sum Finset.univ fun i : ZMod 4 => RM.sum Finset.univ fun j : ZMod 4 => RM.sum Finset.univ fun σ : Bool => RM.rs (Tm r i j) ((hop (i,σ) (j,σ)).add (hop (i,σ) (j,σ)).st))
  rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at a
lemma hx_RM (x : S) : RM (D.hx o x) := by
  unfold Local.hx
  refine ((hRaw_RM o x).sub (RM.rs _ RM.one)).sub (RM.rs _ (emb_RM x ?_))
  have : (fun s : Loc => ((nocc s : ℂ) - 2)) = fun s => (((nocc s : ℝ) - 2 : ℝ) : ℂ) := by funext s; push_cast; rfl
  rw [this]; exact RM.dg _
lemma PX_RM (X : Finset S) : RM (D.PX X) := prodEmb_RM fun x => by
  by_cases k : x ∈ X <;> simp only [k, if_true, if_false]; exacts [(kb_RM _ _).add (kb_RM _ _), RM.one]
lemma RX_RM (X : Finset S) : RM (D.RX o X) := RM.fc (RM.sum _ fun x => hx_RM D o x) fun t => t⁻¹
lemma SX_RM (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (h : RM A) : RM (D.SX o X A) :=
  (((RX_RM D o X).mul h).mul (PX_RM D X)).sub (((PX_RM D X).mul h).mul (RX_RM D o X))
lemma offX_RM (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (h : RM A) : RM (D.offX X A) :=
  (((PX_RM D X).mul h).mul (RM.one.sub (PX_RM D X))).add (((RM.one.sub (PX_RM D X)).mul h).mul (PX_RM D X))
lemma bF_RM (x : S) : RM (D.bF x) := emb_RM x (kb_RM _ _)
lemma qF_RM (x : S) : RM (D.qF x) := RM.one.sub (emb_RM x ((kb_RM _ _).add (kb_RM _ _)))
end loc

section tor
variable (D : Local) (L : ℕ) [NeZero L]
lemma S1e_RM (e : Link L) : RM (S1e D L e) := SX_RM D _ _ (Wop_RM _ _ _ _)
lemma S1_RM : RM (HI.S1 D L) := RM.sum _ fun e => S1e_RM D L e
lemma A2_RM (e e' : Link L) : RM (A2 D L e e') := by
  have w : RM (We D L e') := Wop_RM _ _ _ _
  have b : RM (We D L e' - (1/2:ℂ) • D.offX e'.set (We D L e')) := w.sub (by
    have := RM.rs (1/2) (offX_RM D e'.set w); push_cast at this; exact this)
  exact ((S1e_RM D L e).mul b).sub (b.mul (S1e_RM D L e))
lemma S2_RM : RM (HI.S2 D L) := RM.sum _ fun e => RM.sum _ fun e' => by
  split_ifs
  · exact SX_RM D _ _ (A2_RM D L e e')
  · intro i j; simp
lemma Urot_RM (ε : ℝ) : RM (Urot D L ε) := (RM.ue (RM.rs _ (S2_RM D L))).mul (RM.ue (RM.rs _ (S1_RM D L)))
lemma Qop_RM : RM (Qop L) := RM.dg _
lemma Sop_RM : RM (Sop L) := RM.dg _
lemma Hel_RM (ε : ℝ) : RM (Hel D L ε) := (RM.sum _ fun x => hRaw_RM _ x).add (RM.rs _ (RM.sum _ fun e => Wop_RM _ _ _ _))
/-- **`Ĥ` is real in the occupation basis** -/
theorem Hhat_RM (ε : ℝ) : RM (Hhat D L ε) := by
  have u := Urot_RM D L ε
  exact RM.rs _ (((u.mul (((Hel_RM D L ε).sub (RM.rs _ RM.one)).sub (RM.rs _ (Qop_RM L)))).mul u.st).sub (RM.rs _ ((RM.rs _ RM.one).add (RM.rs _ (Qop_RM L)))))
end tor

/-! ## The model -/
/-- a trivial layer -/
def layTriv (s : FHG.Shape) : FHG.Layer s := { ι := Unit, A := 0, H := 0, Q := 0, S := 0, b := fun _ => 0, pi := fun _ => 0 }
/-- the layer of `D`: side `n + 1` in the first direction -/
def layD (D : Local) (ε : ℝ) (n b : ℕ) (p : Bool) : FHG.Layer ⟨n + 1, b, p⟩ :=
  let pr : (⟨n + 1, b, p⟩ : FHG.Shape).V → HI.Site (n + 1) := fun x => ((x.1.1 : ZMod (n + 1)), (x.2.1 : ZMod (n + 1)))
  { ι := Fock (n + 1)
    A := (D.g / ε ^ 2) • ∑ x, rpt (D.qF (pr x))
    H := rpt (Hhat D (n + 1) ε)
    Q := rpt (Qop (n + 1))
    S := rpt (Sop (n + 1))
    b := fun x => rpt (D.bF (pr x))
    pi := fun x => rpt (D.qF (pr x)) }
def layM (D : Local) (ε : ℝ) : (s : FHG.Shape) → FHG.Layer s
  | ⟨0, b, p⟩ => layTriv _
  | ⟨n + 1, b, p⟩ => layD D ε n b p
/-- the data of Part G made from `D`; `Zex` and `pref` are not read by `Ok` and `TieS` and are arbitrary here -/
def modelOf (D : Local) (Zex : (ε μ ν : ℝ) → (d J : ℕ) → FHG.Fld → ℝ → ℝ) (pref : FHG.Fix3 → FHG.Par → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot) : FHG.Model where
  τ := D.τ
  g0 := D.g
  μs := 1
  cμ := 1
  lay := layM D
  Zex := Zex
  pref := pref
lemma qf_sum {n ι : Type} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℝ) (c : ℝ) (ψ : n → ℝ) : FHG.qf (c • ∑ i ∈ s, A i) ψ = c * ∑ i ∈ s, FHG.qf (A i) ψ := by
  unfold FHG.qf; rw [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
theorem modelOf_Ok {D : Local} (hD : D.Good) (Zex pref) : (modelOf D Zex pref).Ok := by
  refine ⟨⟨hD.τpos, g_pos hD, one_pos, le_rfl, one_pos⟩, fun ε s => ?_, fun ε s ψ h0 => ?_⟩
  · obtain ⟨a, b, p⟩ := s
    cases a with
    | zero => exact Fintype.card_pos_iff.mpr ⟨()⟩
    | succ n => exact Fintype.card_pos_iff.mpr ⟨(fun _ _ => false : Fock (n + 1))⟩
  · obtain ⟨a, b, p⟩ := s
    cases a with
    | zero =>
      have : ∀ ψ : Unit → ℝ, FHG.qf (0 : Matrix Unit Unit ℝ) ψ = 0 := fun ψ => by unfold FHG.qf; rw [zero_mulVec, dotProduct_zero]
      exact le_of_eq ((congrArg _ (Finset.sum_eq_zero fun x _ => this ψ)).trans ((mul_zero _).trans (this ψ).symm))
    | succ n => exact (qf_sum _ _ _ _).ge
lemma cxr_one {n : Type} [Fintype n] [DecidableEq n] : cxr (1 : Matrix n n ℝ) = 1 := cx_one
/-- **`TieS` holds for `modelOf D`** with `W = 1` and no additive constant -/
theorem modelOf_TieS (D : Local) (Zex pref) : TieS D (modelOf D Zex pref) 0 := by
  refine ⟨rfl, rfl, fun ε L nz h0 hev h4 => ?_⟩
  cases L with
  | zero => exact absurd rfl nz.out
  | succ n =>
    refine ⟨0, (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ), by simp, ?_⟩
    have one : ∀ {X : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ} {Y : FOp (n + 1)}, cx X = Y → cxr (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ) * cx X = Y * cxr (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ) := fun {X Y} h => by
      rw [cxr_one, h]; exact (one_mul Y).trans (mul_one Y).symm
    have site : ∀ x : HI.Site (n + 1), (((vE (n + 1) x).1.1 : ZMod (n + 1)), ((vE (n + 1) x).2.1 : ZMod (n + 1))) = x := fun x => Prod.ext (ZMod.natCast_zmod_val x.1) (ZMod.natCast_zmod_val x.2)
    refine ⟨?_, ?_, one ?_, one (cx_rpt (Qop_RM _)), one (cx_rpt (Sop_RM _)), fun x => one ?_, fun x => one ?_⟩
    · rw [cxr_one]; exact (congrArg (· * _) conjTranspose_one).trans (one_mul _)
    · rw [cxr_one]; exact (congrArg (_ * ·) conjTranspose_one).trans (mul_one _)
    · rw [zero_mul, Complex.ofReal_zero, zero_smul, add_zero]; exact cx_rpt (Hhat_RM D _ ε)
    · refine (cx_rpt (bF_RM D _)).trans ?_; exact congrArg D.bF (site x)
    · refine (cx_rpt (qF_RM D _)).trans ?_; exact congrArg D.qF (site x)
/-- the hypotheses `D.Good`, `M.Ok`, `TieS` are consistent -/
theorem TieS_sat : ∃ (D : Local) (M : FHG.Model), D.Good ∧ M.Ok ∧ TieS D M 0 := by
  obtain ⟨D, hD⟩ := exists_good
  exact ⟨D, modelOf D (fun _ _ _ _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ _ => 0), hD, modelOf_Ok hD _ _, modelOf_TieS D _ _⟩
end FH.HX
#print axioms FH.HX.modelOf_TieS
#print axioms FH.HX.TieS_sat
