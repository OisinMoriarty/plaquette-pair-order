/-
FH.HX_Two: transport of the two-plaquette matrix elements (A3) to an edge of the torus:
`P W R W P = -(v₀ + f(n_x + n_y))P - J(b_x†b_y + h.c.)` for `X = {x,y}` and any injective order of the plaquettes.
-/
import FH.HX_I14

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
open FH.HI.Local (o2)

section Hom
variable {S : Type} [Fintype S] [DecidableEq S]
/-- two places -/
def pl2 (x y : S) : Bool → S := fun b => if b then y else x
def Off (x y : S) : Type := {z : S // z ≠ x ∧ z ≠ y}
instance (x y : S) : Fintype (Off x y) := by unfold Off; infer_instance
instance (x y : S) : DecidableEq (Off x y) := by unfold Off; infer_instance
def spl {x y : S} (h : x ≠ y) : (S → Loc) ≃ (Bool → Loc) × (Off x y → Loc) where
  toFun s := (fun b => s (pl2 x y b), fun z => s z.1)
  invFun p z := if h1 : z = x then p.1 false else if h2 : z = y then p.1 true else p.2 ⟨z, h1, h2⟩
  left_inv s := by
    funext z; by_cases h1 : z = x
    · simp [h1, pl2]
    · by_cases h2 : z = y
      · subst h2; simp [h1, pl2]
      · simp [h1, h2]
  right_inv p := by
    refine Prod.ext (funext fun b => ?_) (funext fun z => ?_)
    · cases b
      · simp [pl2]
      · simp [pl2, h.symm]
    · simp [z.2.1, z.2.2]
variable {x y : S} (h : x ≠ y)
/-- `O ↦ O ⊗ 1` -/
def hTwo (O : Matrix (Bool → Loc) (Bool → Loc) ℂ) : Matrix (S → Loc) (S → Loc) ℂ := (O ⊗ₖ (1 : Matrix (Off x y → Loc) (Off x y → Loc) ℂ)).submatrix (spl h) (spl h)
lemma hm_mul (A B) : hTwo h (A * B) = hTwo h A * hTwo h B := by unfold hTwo; rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
lemma hm_add (A B) : hTwo h (A + B) = hTwo h A + hTwo h B := by unfold hTwo; rw [add_kronecker]; rfl
lemma hm_smul (c : ℂ) (A) : hTwo h (c • A) = c • hTwo h A := by unfold hTwo; rw [smul_kronecker]; rfl
lemma hm_one : hTwo h 1 = 1 := by unfold hTwo; rw [one_kronecker_one, submatrix_one_equiv]
lemma hm_neg (A) : hTwo h (-A) = -hTwo h A := by have := hm_smul h (-1) A; simpa using this
lemma hm_sub (A B) : hTwo h (A - B) = hTwo h A - hTwo h B := by rw [sub_eq_add_neg, hm_add, hm_neg, ← sub_eq_add_neg]
lemma hm_star (A) : hTwo h Aᴴ = (hTwo h A)ᴴ := by unfold hTwo; rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
lemma hm_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Bool → Loc) (Bool → Loc) ℂ) : hTwo h (∑ i ∈ s, A i) = ∑ i ∈ s, hTwo h (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => have := hm_smul h 0 0; simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hm_add, ih]
lemma hm_app (O) (s s' : S → Loc) : hTwo h O s s' = O (fun b => s (pl2 x y b)) (fun b => s' (pl2 x y b)) * if ∀ z, z ≠ x → z ≠ y → s z = s' z then 1 else 0 := by
  show O _ _ * (1 : Matrix (Off x y → Loc) (Off x y → Loc) ℂ) (fun z => s z.1) (fun z => s' z.1) = _
  rw [one_apply]; congr 1; refine if_congr ?_ rfl rfl
  exact ⟨fun e z h1 h2 => congrFun e ⟨z, h1, h2⟩, fun e => funext fun z => e z.1 z.2.1 z.2.2⟩
lemma hm_emb (b : Bool) (O : Matrix Loc Loc ℂ) : hTwo h (emb b O) = emb (pl2 x y b) O := by
  ext s s'; rw [hm_app, emb_entry, emb_entry]
  have : (∀ z, z ≠ pl2 x y b → s z = s' z) ↔ (∀ c, c ≠ b → s (pl2 x y c) = s' (pl2 x y c)) ∧ ∀ z, z ≠ x → z ≠ y → s z = s' z := by
    constructor
    · refine fun H => ⟨fun c hc => H _ ?_, fun z h1 h2 => H z ?_⟩
      · cases b <;> cases c <;> simp_all [pl2] <;> first | exact h | exact Ne.symm h
      · cases b <;> simp [pl2, h1, h2]
    · rintro ⟨H1, H2⟩ z hz
      by_cases h1 : z = x
      · cases b
        · exact absurd h1 hz
        · rw [h1]; exact H1 false (by simp)
      · by_cases h2 : z = y
        · cases b
          · rw [h2]; exact H1 true (by simp)
          · exact absurd h2 hz
        · exact H2 z h1 h2
  by_cases c1 : ∀ c, c ≠ b → s (pl2 x y c) = s' (pl2 x y c)
  · by_cases c2 : ∀ z, z ≠ x → z ≠ y → s z = s' z
    · rw [if_pos c1, if_pos c2, if_pos (this.mpr ⟨c1, c2⟩), mul_one]
    · rw [if_neg c2, if_neg fun e => c2 (this.mp e).2, mul_zero]
  · rw [if_neg c1, if_neg fun e => c1 (this.mp e).1, zero_mul]
variable {o : S → ℕ} (ho : Function.Injective o) (h0 : o x = 0) (h1 : o y = 1)
include ho h0 h1
lemma hm_JW (b : Bool) : hTwo h (JW o2 b) = JW o (pl2 x y b) := by
  unfold JW; ext s s'
  rw [hm_app]
  by_cases e : s = s'
  · subst e; simp only [diagonal_apply_eq, implies_true, if_true, mul_one, Fintype.prod_bool]
    cases b
    · have : ∀ z, ¬ o z < o (pl2 x y false) := fun z => by simp [pl2, h0]
      simp only [this, if_false, Finset.prod_const_one]; simp [o2]
    · have : ∀ z, (o z < o (pl2 x y true)) ↔ z = x := fun z => by
        simp only [pl2, if_true, h1, Nat.lt_one_iff]; exact ⟨fun hz => ho (hz.trans h0.symm), fun hz => by rw [hz, h0]⟩
      simp only [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]; simp [o2, pl2]
  · rw [diagonal_apply_ne _ e]
    by_cases c : (fun b => s (pl2 x y b)) = fun b => s' (pl2 x y b)
    · rw [if_neg, mul_zero]; intro H; apply e; funext z
      by_cases h1 : z = x
      · rw [h1]; exact congrFun c false
      · by_cases h2 : z = y
        · rw [h2]; exact congrFun c true
        · exact H z h1 h2
    · rw [diagonal_apply_ne _ c, zero_mul]
lemma hm_c (b : Bool) (m : LMode) : hTwo h (cOp o2 b m) = cOp o (pl2 x y b) m := by
  show hTwo h (JW o2 b * emb b (cLoc m)) = JW o _ * emb _ (cLoc m); rw [hm_mul, hm_JW h ho h0 h1, hm_emb]
lemma hm_hRaw (b : Bool) : hTwo h (hRaw o2 b) = hRaw o (pl2 x y b) := by
  unfold hRaw; simp only [hm_add, hm_neg, hm_smul, hm_sum, hm_mul, hm_star, hm_c h ho h0 h1]
lemma hm_hx (D : Local) (b : Bool) : hTwo h (D.hx o2 b) = D.hx o (pl2 x y b) := by
  unfold Local.hx; simp only [hm_sub, hm_smul, hm_one, hm_hRaw h ho h0 h1, hm_emb]
lemma hm_W (r : ℝ) : hTwo h (Wop o2 r false true) = Wop o r x y := by
  unfold Wop; simp only [hm_add, hm_neg, hm_smul, hm_sum, hm_mul, hm_star, hm_c h ho h0 h1]; rfl
end Hom

section Alg
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma herm3 {A B : Matrix n n ℂ} (hA : Herm A) (hB : Herm B) : Herm (A * B * A) := by
  unfold Herm at *; rw [conjTranspose_mul, conjTranspose_mul, hA, hB, mul_assoc]
lemma inv_uniq {k R R' P : Matrix n n ℂ} (h1 : R * k = 1 - P) (h2 : k * R' = 1 - P) (h3 : R * P = 0) (h4 : P * R' = 0) : R = R' := by
  calc R = R * (1 - P) := by rw [mul_sub, h3, mul_one, sub_zero]
    _ = R * k * R' := by rw [← h2, mul_assoc]
    _ = R' := by rw [h1, sub_mul, h4, one_mul, sub_zero]
lemma alg4 (a b c d : Matrix n n ℂ) : (a + b) * (c + d) = b * d + b * c + (a * d + a * c) := by noncomm_ring
lemma algn1 {e f c d : Matrix n n ℂ} (h1 : e * e = e) (h2 : e * f = 0) : e * (e * d + e * c + (f * d + f * c)) = e * d + e * c := by
  simp only [mul_add, ← mul_assoc, h1, h2, zero_mul, add_zero]
lemma algn2 {e f c d : Matrix n n ℂ} (h1 : d * d = d) (h2 : d * c = 0) (h3 : d * e = e * d) (h4 : d * f = f * d) : d * (e * d + e * c + (f * d + f * c)) = e * d + f * d := by
  simp only [mul_add, ← mul_assoc, h3, h4]; simp only [mul_assoc, h1, h2, mul_zero, add_zero]
lemma algf (v f J : ℝ) (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 : Matrix n n ℂ) :
    -((v + f * (1 + 1) : ℝ):ℂ) • m1 + (0:ℂ) • m2 + ((0:ℂ) • m3 + (0:ℂ) • m4) + ((0:ℂ) • m5 + -((v + f * 1 : ℝ):ℂ) • m6 + (-(J:ℂ) • m7 + (0:ℂ) • m8))
    + ((0:ℂ) • m9 + -(J:ℂ) • m10 + (-((v + f * 1 : ℝ):ℂ) • m11 + (0:ℂ) • m12) + ((0:ℂ) • m13 + (0:ℂ) • m14 + ((0:ℂ) • m15 + -((v + f * 0 : ℝ):ℂ) • m16)))
    = -((v:ℂ) • (m1 + m6 + (m11 + m16)) + (f:ℂ) • (m1 + m6 + (m1 + m11)) + (J:ℂ) • (m7 + m10)) := by push_cast; module
end Alg

section Two
variable {D : Local} (hD : D.Good)
abbrev B2 := Matrix (Bool → Loc) (Bool → Loc) ℂ
lemma emb2 (A B : Matrix Loc Loc ℂ) (s s' : Bool → Loc) : (emb false A * emb true B) s s' = A (s false) (s' false) * B (s true) (s' true) := by
  unfold emb; rw [prodEmb_mul]; unfold prodEmb; rw [Fintype.prod_bool]; simp [mul_comm]
lemma sum2 (F : (Bool → Loc) → ℂ) : ∑ s, F s = ∑ p : Loc × Loc, F (fun b => if b then p.2 else p.1) := by
  refine (Equiv.sum_comp (⟨fun p b => if b then p.2 else p.1, fun s => (s false, s true), fun p => rfl, fun s => by funext b; cases b <;> rfl⟩ : Loc × Loc ≃ (Bool → Loc)) F).symm
lemma pV (D : Local) (a b : Bool) (s : Bool → Loc) : D.pairV a b s = (vv D a (s false) : ℂ) * vv D b (s true) := rfl
/-- `(|a'⟩⟨a'| ⊗ |b'⟩⟨b'|) M (|a⟩⟨a| ⊗ |b⟩⟨b|)` -/
lemma sand2 (M : B2) (a' b' a b : Bool) : (emb false (kb (vv D a') (vv D a')) * emb true (kb (vv D b') (vv D b'))) * M * (emb false (kb (vv D a) (vv D a)) * emb true (kb (vv D b) (vv D b)))
    = (inner ℂ (D.pairV a' b') (act M (D.pairV a b)) : ℂ) • (emb false (kb (vv D a') (vv D a)) * emb true (kb (vv D b') (vv D b))) := by
  ext s t
  rw [Matrix.smul_apply, PiLp.inner_apply, mul_apply, smul_eq_mul, Finset.sum_mul]
  simp only [mul_apply (M := _ * _) (N := M), Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [act_apply, RCLike.inner_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [emb2, emb2, emb2, pV, pV]; unfold kb; simp only [map_mul, Complex.conj_ofReal]; ring
include hD
set_option maxRecDepth 4000 in
/-- the compression of `W R W` to the two successful plaquettes -/
lemma two_plaq : let P : B2 := D.pS false * D.pS true
    P * (Wop o2 D.r false true * D.RX o2 {false,true} * Wop o2 D.r false true) * P =
      -((D.v0:ℂ) • P + (D.f:ℂ) • (((D.bF false)ᴴ * D.bF false + (D.bF true)ᴴ * D.bF true) * P) + (D.Js:ℂ) • ((D.bF false)ᴴ * D.bF true + (D.bF true)ᴴ * D.bF false)) := by
  intro P
  set M : B2 := Wop o2 D.r false true * D.RX o2 {false,true} * Wop o2 D.r false true with hM
  have hv : ∀ a' b' a b, (inner ℂ (D.pairV a' b') (act M (D.pairV a b)) : ℂ) = - D.vEnt a' b' a b := fun a' b' a b => by
    unfold Local.vEnt; rw [neg_neg, hM]; unfold Local.RX; rw [Finset.sum_pair (by simp)]
  have Mc : Cons M := ((Wop_cons _ _ _ _).mul (RX_cons _ _)).mul (Wop_cons _ _ _ _)
  have Mh : Herm M := herm3 (Wop_herm _ _ _ _) (RX_herm D _ _)
  have z : ∀ a' b' a b : Bool, (if a' then 1 else 0 : ℕ) + (if b' then 1 else 0) ≠ (if a then 1 else 0) + (if b then 1 else 0) → D.vEnt a' b' a b = 0 := fun a' b' a b hne => by
    rw [← neg_eq_zero, ← hv, PiLp.inner_apply]; refine Finset.sum_eq_zero fun s _ => ?_
    rw [act_apply, RCLike.inner_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun t _ => ?_
    rw [pV, pV]
    by_cases h1 : M s t = 0
    · rw [h1]; ring
    by_cases h2 : vv D a (t false) = 0
    · rw [h2]; simp
    by_cases h3 : vv D b (t true) = 0
    · rw [h3]; simp
    by_cases h4 : vv D a' (s false) = 0
    · rw [h4]; simp
    by_cases h5 : vv D b' (s true) = 0
    · rw [h5]; simp
    exfalso; apply hne
    have n : ∀ {c u}, vv D c u ≠ 0 → nocc u = 2 + 2 * (if c then 1 else 0) := fun {c u} h => by
      cases c
      · exact nocc2 hD h
      · exact nocc4 hD h
    have e := Mc.entry h1
    unfold cc2 cnt at e; simp only [Fintype.sum_bool, Prod.mk.injEq] at e
    have a1 := n h2; have a2 := n h3; have a3 := n h4; have a4 := n h5
    rw [nocc_split] at a1 a2 a3 a4; omega
  have ex2 : D.vEnt false true true false = D.Js := by
    have e := hD.exch
    have k : (inner ℂ (D.pairV false true) (act M (D.pairV true false)) : ℂ) = conj (inner ℂ (D.pairV true false) (act M (D.pairV false true)) : ℂ) := by
      rw [inner_conj_symm, inner_act_left, show Mᴴ = M from Mh]
    rw [hv, hv, e] at k; have := neg_inj.mp (k.trans (by simp : conj (-(D.Js:ℂ)) = -(D.Js:ℂ))); exact this
  have p : ∀ a : Bool, (D.pS a : B2) = emb a (kb (vv D false) (vv D false)) + emb a (kb (vv D true) (vv D true)) := fun a => by unfold Local.pS; rw [emb_add]; rfl
  have hP : P = ∑ a : Bool, ∑ b : Bool, emb false (kb (vv D a) (vv D a)) * emb true (kb (vv D b) (vv D b)) := by
    show D.pS false * D.pS true = _; rw [p, p]; simp only [Fintype.sum_bool]; exact alg4 _ _ _ _
  have L : P * M * P = ∑ a' : Bool, ∑ b' : Bool, ∑ a : Bool, ∑ b : Bool, (-D.vEnt a' b' a b) • (emb false (kb (vv D a') (vv D a)) * emb true (kb (vv D b') (vv D b))) := by
    rw [hP, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [sand2, hv]
  have bs : ∀ a : Bool, (D.bF a : B2)ᴴ = emb a (kb D.v4 D.v2) := fun a => by unfold Local.bF; rw [emb_star, kb_star]
  have bb : ∀ a : Bool, (D.bF a : B2)ᴴ * D.bF a = emb a (kb (vv D true) (vv D true)) := fun a => by rw [bs]; unfold Local.bF; rw [emb_mul, k22 hD]; rfl
  have x1 : (D.bF false : B2)ᴴ * D.bF true = emb false (kb (vv D true) (vv D false)) * emb true (kb (vv D false) (vv D true)) := by rw [bs]; rfl
  have x2 : (D.bF true : B2)ᴴ * D.bF false = emb false (kb (vv D false) (vv D true)) * emb true (kb (vv D true) (vv D false)) := by rw [bs]; unfold Local.bF; rw [emb_comm (by simp)]; rfl
  have ov : ∀ a : Bool, ∀ c d : Bool, (emb a (kb (vv D c) (vv D c)) : B2) * emb a (kb (vv D d) (vv D d)) = if c = d then emb a (kb (vv D c) (vv D c)) else 0 := fun a c d => by
    rw [emb_mul, kb_mul, ovl hD]; split_ifs with e
    · subst e; simp
    · simp only [Complex.ofReal_zero]; rw [zero_smul]; have := emb_smul a 0 (0 : Matrix Loc Loc ℂ); simpa using this
  have hP4 := hP; simp only [Fintype.sum_bool] at hP4
  have cm : ∀ a b : Bool, (emb true (kb (vv D b) (vv D b)) : B2) * emb false (kb (vv D a) (vv D a)) = emb false (kb (vv D a) (vv D a)) * emb true (kb (vv D b) (vv D b)) := fun a b => emb_comm (by simp) _ _
  have n1 : ((D.bF false)ᴴ * D.bF false : B2) * P = emb false (kb (vv D true) (vv D true)) * emb true (kb (vv D true) (vv D true)) + emb false (kb (vv D true) (vv D true)) * emb true (kb (vv D false) (vv D false)) := by
    rw [bb, hP4]; exact algn1 ((ov false true true).trans (if_pos rfl)) ((ov false true false).trans (if_neg (by simp)))
  have n2 : ((D.bF true)ᴴ * D.bF true : B2) * P = emb false (kb (vv D true) (vv D true)) * emb true (kb (vv D true) (vv D true)) + emb false (kb (vv D false) (vv D false)) * emb true (kb (vv D true) (vv D true)) := by
    rw [bb, hP4]; exact algn2 ((ov true true true).trans (if_pos rfl)) ((ov true true false).trans (if_neg (by simp))) (cm true true) (cm false true)
  rw [L, add_mul, n1, n2, x1, x2, hP4]
  simp only [Fintype.sum_bool]
  rw [z true true true false (by simp), z true true false true (by simp), z true true false false (by simp), z true false true true (by simp), z true false false false (by simp),
    z false true true true (by simp), z false true false false (by simp), z false false true true (by simp), z false false true false (by simp), z false false false true (by simp),
    hD.diag, hD.diag, hD.diag, hD.diag, hD.exch, ex2]
  simp only [if_true, if_false, Bool.false_eq_true, neg_zero, add_zero, zero_add]
  exact algf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
/-- `P W R W P` on the torus -/
theorem edge_PWRWP {L : ℕ} [NeZero L] (hL : 2 ≤ L) {x y : Site L} (hxy : x ≠ y) : let P : FOp L := D.PX {x,y}
    P * (Wop (oT L) D.r x y * D.RX (oT L) {x,y} * Wop (oT L) D.r x y) * P =
      -((D.v0:ℂ) • P + (D.f:ℂ) • (((D.bF x)ᴴ * D.bF x + (D.bF y)ᴴ * D.bF y) * P) + (D.Js:ℂ) • ((D.bF x)ᴴ * D.bF y + (D.bF y)ᴴ * D.bF x)) := by
  haveI : Fact (1 < L) := ⟨hL⟩
  have ho := oT_inj L
  -- the first two places of the order
  set u : Site L := (0,0) with hu
  set w : Site L := (0,1) with hw
  have huw : u ≠ w := by intro h; have := congrArg Prod.snd h; simp [hu, hw] at this
  have o0 : oT L u = 0 := by simp [oT, hu]
  have o1 : oT L w = 1 := by simp [oT, hw, ZMod.val_one]
  have P2 : ∀ (S : Type) [Fintype S] [DecidableEq S] (a b : S), a ≠ b → (D.PX {a,b} : Matrix (S → Loc) (S → Loc) ℂ) = D.pS a * D.pS b := fun S _ _ a b h => by
    rw [PX_ins hD (by simpa using h), ← insert_empty_eq b, PX_ins hD (by simp), PX_emp, mul_one]
  have hb : ∀ b, hTwo huw (D.bF b) = D.bF (pl2 u w b) := fun b => hm_emb huw b _
  have hp : ∀ b, hTwo huw (D.pS b) = D.pS (pl2 u w b) := fun b => hm_emb huw b _
  -- the resolvent is transported by its algebra
  have hR : hTwo huw (D.RX o2 {false,true}) = D.RX (oT L) {u,w} := by
    obtain ⟨a1, a2, a3, a4⟩ := RX_alg hD (o := o2) {false,true}
    obtain ⟨b1, b2, b3, b4⟩ := RX_alg hD (o := oT L) {u,w}
    have k : hTwo huw (kX D o2 {false,true}) = kX D (oT L) {u,w} := by
      unfold kX; rw [Finset.sum_pair (by simp), Finset.sum_pair huw, hm_add, hm_hx huw ho o0 o1, hm_hx huw ho o0 o1]; rfl
    have p : hTwo huw (D.PX {false,true}) = D.PX {u,w} := by rw [P2 _ _ _ (by simp), P2 _ _ _ huw, hm_mul, hp, hp]; rfl
    have a2' := congrArg (hTwo huw) a2; have a3' := congrArg (hTwo huw) a3
    rw [hm_mul, k] at a2'
    rw [hm_mul, p, show hTwo huw 0 = 0 by have := hm_smul huw 0 0; simpa using this] at a3'
    have q : hTwo huw (D.QX {false,true}) = 1 - D.PX {u,w} := by unfold Local.QX; rw [hm_sub, hm_one, p]
    rw [q] at a2'
    exact inv_uniq a2' b1 a3' b4
  have key := congrArg (hTwo huw) (two_plaq hD)
  simp only [hm_mul, hm_neg, hm_add, hm_smul, hm_star, hR, hm_W huw ho o0 o1, hb, hp] at key
  -- a permutation takes the first two places to the edge
  obtain ⟨g, g1, g2⟩ : ∃ g : Site L ≃ Site L, g u = x ∧ g w = y := by
    refine ⟨(Equiv.swap u x).trans (Equiv.swap (Equiv.swap u x w) y), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hxy]
      intro h; have := congrArg (Equiv.swap u x) h; rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this; exact huw this
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  obtain ⟨U, hU, -⟩ := exists_im (oT L) ho g
  have k2 := congrArg (cj U) key
  have im : ({u,w} : Finset (Site L)).image g = {x,y} := by rw [Finset.image_insert, Finset.image_singleton, g1, g2]
  have pu : pl2 u w false = u := rfl
  have pw : pl2 u w true = w := rfl
  simp only [cj_mul hU.u2, cj_neg, cj_add, cj_smul, cj_star, cov_RX hU, cov_Wop hU, cov_b hD hU, cov_p hD hU, im, pu, pw, g1, g2] at k2
  intro P; rw [show P = D.pS x * D.pS y from P2 _ _ _ hxy]; exact k2
#print axioms edge_PWRWP
end Two
end FH.HX
