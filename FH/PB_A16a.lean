/-
FH.PB_A16a: **(A9) for one layer of the plaquette model with tilts, hop by hop** (`ser_sum`): the lists of commutators `ser1`, `ser2` of FH.PA_Let, with their tilt factors, sum to `U (H₀+εW) U⁻¹ - H₀`. Lemma A.3 (`A3`), the hop decompositions of `S₁, S₂, A₂`. No axioms, no `sorry`.
-/
import FH.PB_Lie
import FH.PB_Basis
import FH.HX_TZL
open Matrix FH.HX.Pm FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PB
section lin
variable {D : Local} {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} {ι : Type*}
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
lemma SX_add (X : Finset S) (A B : MM) : D.SX o X (A + B) = D.SX o X A + D.SX o X B := by unfold Local.SX; noncomm_ring
lemma SX_smul (X : Finset S) (c : ℂ) (A : MM) : D.SX o X (c • A) = c • D.SX o X A := by unfold Local.SX; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
lemma SX_zero (X : Finset S) : D.SX o X (0 : MM) = 0 := by unfold Local.SX; simp
lemma SX_sum (X : Finset S) (s : Finset ι) (A : ι → MM) : D.SX o X (∑ i ∈ s, A i) = ∑ i ∈ s, D.SX o X (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SX_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, SX_add, ih]
lemma offX_add (X : Finset S) (A B : MM) : D.offX X (A + B) = D.offX X A + D.offX X B := by unfold Local.offX; noncomm_ring
lemma offX_smul (X : Finset S) (c : ℂ) (A : MM) : D.offX X (c • A) = c • D.offX X A := by unfold Local.offX; simp only [mul_smul_comm, smul_mul_assoc, smul_add]
lemma offX_zero (X : Finset S) : D.offX X (0 : MM) = 0 := by unfold Local.offX; simp
lemma offX_sum (X : Finset S) (s : Finset ι) (A : ι → MM) : D.offX X (∑ i ∈ s, A i) = ∑ i ∈ s, D.offX X (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [offX_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, offX_add, ih]
/-- **Lemma A.3**: `[S_X(A), H₀] = -off_X A` -/
theorem A3 (hD : D.Good) (ho : Function.Injective o) (X : Finset S) {A : MM} (hA : Al o X false A) : D.SX o X A * (∑ x, D.hx o x) - (∑ x, D.hx o x) * D.SX o X A = -D.offX X A := by
  obtain ⟨r1, r2, -, -⟩ := RX_alg hD (o := o) X
  have k1 := kX_P hD (o := o) X
  have k2 := P_kX hD (o := o) X
  have sp : (∑ x, D.hx o x : MM) = kX D o X + ∑ x ∈ Xᶜ, D.hx o x := by unfold kX; rw [Finset.sum_add_sum_compl]
  have cm : D.SX o X A * (∑ x ∈ Xᶜ, D.hx o x) = (∑ x ∈ Xᶜ, D.hx o x) * D.SX o X A :=
    Al.comm ho (disjoint_compl_right (a := X)) (Al.SX hD hA) (Al.sum _ fun x hx => Al.hx x hx)
  rw [sp, mul_add, add_mul, cm]
  have e1 : D.SX o X A * kX D o X = -(D.PX X * A * D.QX X) := by
    unfold Local.SX; rw [sub_mul, mul_assoc _ (D.PX X), k2, mul_zero, zero_sub, mul_assoc _ (D.RX o X), r2]
  have e2 : kX D o X * D.SX o X A = D.QX X * A * D.PX X := by
    unfold Local.SX; rw [mul_sub, ← mul_assoc, ← mul_assoc, r1, ← mul_assoc, ← mul_assoc, k1, zero_mul, zero_mul, sub_zero]
  rw [e1, e2]; unfold Local.offX; abel
end lin

section hops
variable {D : Local} (hD : D.Good) (s : FHG.Shape) (θ : Bd s → ℝ) (ε : ℝ)
/-- tilt factor of a hop, of a list of hops -/
def cc (a : At s) : ℝ := Real.exp (θ a.1 * dA s a)
def cl (l : List (At s)) : ℝ := (l.map (cc s θ)).prod
def p2 (p : At s × At s) : List (At s) := [p.1, p.2]
lemma cl_nil : cl s θ [] = 1 := rfl
lemma cl_cons (a) (l) : cl s θ (a :: l) = cc s θ a * cl s θ l := by simp [cl]
lemma cl_app (l l') : cl s θ (l ++ l') = cl s θ l * cl s θ l' := by simp [cl]
lemma Wh_Al (a : At s) : Al (ord s) (XA s a) false (Wh D s a) := by
  unfold Wh
  refine .neg (.sum _ fun i _ => .sum _ fun j _ => .smul _ ?_)
  have h : Al (ord s) (XA s a) false ((cOp (ord s) (bfs a.1) (i, a.2.1))ᴴ * cOp (ord s) (bsn a.1) (j, a.2.1)) := .hop (by simp [XA]) (by simp [XA]) _ _
  dsimp only; split_ifs
  · exact h
  · exact h.star
include hD
lemma SA_Al (a : At s) : Al (ord s) (XA s a) false (SA D s a) := .SX hD (Wh_Al s a)
lemma br_Al {A B : As s} (hA : Al (ord s) A.1 false A.2) (hB : Al (ord s) B.1 false B.2) : Al (ord s) (FH.PA.br s A B).1 false (FH.PA.br s A B).2 ∧ (FH.PA.br s A B).2 = A.2 * B.2 - B.2 * A.2 := by
  have a' := hA.mono (Finset.subset_union_left (s₁ := A.1) (s₂ := B.1)); have b' := hB.mono (Finset.subset_union_right (s₁ := A.1) (s₂ := B.1))
  unfold FH.PA.br; dsimp only
  split_ifs with h
  · exact ⟨.zero, by rw [Al.comm (ord_inj s) h hA hB, sub_self]⟩
  · exact ⟨.sub (.mul' a' b') (.mul' b' a'), rfl⟩
def Bh (D : Local) (a : At s) : M1 s := Wh D s a - (1/2:ℂ) • D.offX (XA s a) (Wh D s a)
lemma Bh_Al (a : At s) : Al (ord s) (XA s a) false (Bh s D a) := .sub (Wh_Al s a) (.smul _ (.offX hD (Wh_Al s a)))
lemma A2h_Al (a a' : At s) : Al (ord s) (A2h D s a a').1 false (A2h D s a a').2 ∧ (A2h D s a a').2 = SA D s a * Bh s D a' - Bh s D a' * SA D s a :=
  br_Al hD s (A := (XA s a, SA D s a)) (B := (XA s a', Bh s D a')) (SA_Al hD s a) (Bh_Al hD s a')
lemma S2h_Al (p : At s × At s) : Al (ord s) (S2h D s p).1 false (S2h D s p).2 := .SX hD (A2h_Al hD s p.1 p.2).1
section nrm
open FH.AR
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] nrg nal nalR cpl
/-- `ε ad S₁`, `ε² ad S₂` for single hops, with tilts -/
def T1 (D : Local) (a : At s) : M1 s →L[ℝ] M1 s := ε • adL ((cc s θ a : ℂ) • SA D s a)
def T2 (D : Local) (p : At s × At s) : M1 s →L[ℝ] M1 s := ε ^ 2 • adL ((cl s θ (p2 s p) : ℂ) • (S2h D s p).2)
omit hD in
lemma T1_ap (a) (B : M1 s) : T1 s θ ε D a B = ((ε * cc s θ a : ℝ) : ℂ) • (SA D s a * B - B * SA D s a) := by
  show ((ε:ℝ):ℂ) • ((cc s θ a : ℂ) • SA D s a * B - B * (cc s θ a : ℂ) • SA D s a) = _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]; push_cast; rfl
omit hD in
lemma T2_ap (p) (B : M1 s) : T2 s θ ε D p B = ((ε ^ 2 * cl s θ (p2 s p) : ℝ) : ℂ) • ((S2h D s p).2 * B - B * (S2h D s p).2) := by
  show ((ε ^ 2:ℝ):ℂ) • ((cl s θ (p2 s p) : ℂ) • (S2h D s p).2 * B - B * (cl s θ (p2 s p) : ℂ) • (S2h D s p).2) = _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]; push_cast; rfl
omit hD in
lemma csm (T : M1 s →L[ℝ] M1 s) (c : ℝ) (B : M1 s) : T ((c : ℂ) • B) = (c : ℂ) • T B := map_smul T c B
lemma nest1 (l : List (At s)) : ∀ A : As s, Al (ord s) A.1 false A.2 → Al (ord s) (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).1 false (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).2 ∧
    pl (T1 s θ ε D) l A.2 = ((ε ^ l.length * cl s θ l : ℝ) : ℂ) • (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).2 := by
  induction l with
  | nil => intro A h; exact ⟨h, by simp [pl, cl_nil]⟩
  | cons a l ih =>
    intro A h
    obtain ⟨h1, h2⟩ := br_Al hD s (A := (XA s a, SA D s a)) (SA_Al hD s a) h
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨i1, ?_⟩
    rw [pl_cons]; show pl (T1 s θ ε D) l (T1 s θ ε D a A.2) = _
    rw [T1_ap, csm, ← h2, i2, smul_smul, List.foldl_cons, cl_cons, List.length_cons]; congr 1; push_cast; ring
lemma nest2 (l : List (At s × At s)) : ∀ A : As s, Al (ord s) A.1 false A.2 → 
    pl (T2 s θ ε D) l A.2 = ((ε ^ (2 * l.length) * cl s θ (l.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A).2 := by
  induction l with
  | nil => intro A h; simp [pl, cl_nil]
  | cons a l ih =>
    intro A h
    obtain ⟨h1, h2⟩ := br_Al hD s (A := S2h D s a) (S2h_Al hD s a) h
    rw [pl_cons]; show pl (T2 s θ ε D) l (T2 s θ ε D a A.2) = _
    rw [T2_ap, csm, ← h2, ih _ h1, smul_smul, List.foldl_cons, List.flatMap_cons, cl_app, List.length_cons]; congr 1; unfold p2; push_cast; ring
lemma nest (A : As s) (h : Al (ord s) A.1 false A.2) (l1 l2) : pl (T2 s θ ε D) l2 (pl (T1 s θ ε D) l1 A.2) =
    ((ε ^ (l1.length + 2 * l2.length) * cl s θ (l1 ++ l2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (nst D s A l1 l2).2 := by
  obtain ⟨h1, h2⟩ := nest1 hD s θ ε l1 A h
  rw [h2, csm, nest2 hD s θ ε l2 _ h1, smul_smul, cl_app]; unfold nst; congr 1; push_cast; ring
/-- terms of the first series -/
lemma t_ser1 (a : At s) (l1 l2) : cA (T1 s θ ε D) (T2 s θ ε D) (fun a => ε • ((cc s θ a : ℂ) • Wh D s a)) (fun a => ε • ((cc s θ a : ℂ) • D.offX (XA s a) (Wh D s a))) (a, l2, l1) =
    ((ε ^ (l1.length + 2 * l2.length + 1) * cl s θ (a :: l1 ++ l2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser1 D s a l1 l2).2 := by
  have h := nest hD s θ ε (XA s a, Wh D s a - ((l1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) (.sub (Wh_Al s a) (.smul _ (.offX hD (Wh_Al s a)))) l1 l2
  unfold ser1; dsimp only
  set N := (nst D s (XA s a, Wh D s a - ((l1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) l1 l2).2
  unfold cA; dsimp only
  have e : (w0 l1.length • pl (T1 s θ ε D) l1) (ε • ((cc s θ a : ℂ) • Wh D s a)) - (w1 l1.length • pl (T1 s θ ε D) l1) (ε • ((cc s θ a : ℂ) • D.offX (XA s a) (Wh D s a))) =
      ((w0 l1.length * ε * cc s θ a : ℝ) : ℂ) • pl (T1 s θ ε D) l1 (Wh D s a - ((l1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) := by
    have k1 : ∀ (w : ℝ) (B : M1 s), (w • pl (T1 s θ ε D) l1) (ε • ((cc s θ a : ℂ) • B)) = ((w * ε * cc s θ a : ℝ) : ℂ) • pl (T1 s θ ε D) l1 B := fun w B => by
      show ((w:ℝ):ℂ) • pl (T1 s θ ε D) l1 (((ε:ℝ):ℂ) • ((cc s θ a : ℂ) • B)) = _
      rw [csm, csm, smul_smul, smul_smul]; push_cast; ring_nf
    have k2 : (((l1.length + 1 : ℕ) : ℂ))⁻¹ = (((l1.length + 1 : ℕ) : ℝ)⁻¹ : ℝ) := by push_cast; rfl
    rw [k1, k1, map_sub, k2, csm, smul_sub, smul_smul]; congr 3
    have : w1 l1.length = w0 l1.length * ((l1.length + 1 : ℕ) : ℝ)⁻¹ := by unfold w1 w0; rw [Nat.factorial_succ]; push_cast; rw [mul_inv]; ring
    rw [this]; push_cast; ring
  rw [e]
  show ((w0 l2.length:ℝ):ℂ) • pl (T2 s θ ε D) l2 _ = _
  rw [csm, h, smul_smul, smul_smul, smul_smul, List.cons_append, cl_cons]; congr 1
  unfold w0; push_cast; rw [mul_inv]; ring
/-- terms of the second series -/
lemma t_ser2 (p : At s × At s) (l2) : cB (T2 s θ ε D) (fun p => ε ^ 2 • ((cl s θ (p2 s p) : ℂ) • D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2)) (p, l2) =
    ((ε ^ (2 * (l2.length + 1)) * cl s θ (p.1 :: p.2 :: l2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser2 D s p l2).2 := by
  have h := nest hD s θ ε ((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) (.offX hD (A2h_Al hD s p.1 p.2).1) [] l2
  have p0 : ∀ B : M1 s, pl (T1 s θ ε D) [] B = B := fun B => rfl
  rw [p0] at h
  unfold ser2 cB; dsimp only
  show -(((w1 l2.length:ℝ):ℂ) • pl (T2 s θ ε D) l2 (((ε^2:ℝ):ℂ) • ((cl s θ (p2 s p) : ℂ) • _))) = _
  rw [csm, csm, h, smul_smul, smul_smul, smul_smul, smul_smul, ← neg_smul, cl_cons, cl_cons]; congr 1
  unfold p2 w1; rw [cl_cons, cl_cons, cl_nil]; simp only [List.nil_append, List.length_nil, zero_add]; push_cast; ring
/-- **(A9), hop by hop, with tilts**, entrywise -/
theorem ser_sum : ∃ x y : M1 s, (∀ i j, HasSum (fun q : At s × List (At s × At s) × List (At s) => (((ε ^ (q.2.2.length + 2 * q.2.1.length + 1) * cl s θ (q.1 :: q.2.2 ++ q.2.1.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser1 D s q.1 q.2.2 q.2.1).2) i j) (x i j)) ∧
    (∀ i j, HasSum (fun q : (At s × At s) × List (At s × At s) => (((ε ^ (2 * (q.2.length + 1)) * cl s θ (q.1.1 :: q.1.2 :: q.2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser2 D s q.1 q.2).2) i j) (y i j)) ∧
    x + y = E (((ε ^ 2 : ℝ) : ℂ) • ∑ p, (cl s θ (p2 s p) : ℂ) • (S2h D s p).2) * (E ((ε:ℂ) • ∑ a, (cc s θ a : ℂ) • SA D s a) * ((∑ x, D.hx (ord s) x) + (ε:ℂ) • ∑ a, (cc s θ a : ℂ) • Wh D s a) *
      E (-((ε:ℂ) • ∑ a, (cc s θ a : ℂ) • SA D s a))) * E (-(((ε ^ 2 : ℝ) : ℂ) • ∑ p, (cl s θ (p2 s p) : ℂ) • (S2h D s p).2)) - ∑ x, D.hx (ord s) x := by
  have a1 : ∀ a : At s, ((cc s θ a : ℂ) • SA D s a) * (∑ x, D.hx (ord s) x) - (∑ x, D.hx (ord s) x) * ((cc s θ a : ℂ) • SA D s a) = -((cc s θ a : ℂ) • D.offX (XA s a) (Wh D s a)) := fun a => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, show SA D s a = D.SX (ord s) (XA s a) (Wh D s a) from rfl, A3 hD (ord_inj s) _ (Wh_Al s a), smul_neg]
  have a2 : ∀ p : At s × At s, ((cl s θ (p2 s p) : ℂ) • (S2h D s p).2) * (∑ x, D.hx (ord s) x) - (∑ x, D.hx (ord s) x) * ((cl s θ (p2 s p) : ℂ) • (S2h D s p).2) = -((cl s θ (p2 s p) : ℂ) • D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) := fun p => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, show (S2h D s p).2 = D.SX (ord s) (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2 from rfl, A3 hD (ord_inj s) _ (A2h_Al hD s p.1 p.2).1, smul_neg]
  obtain ⟨x, y, hx, hy, e⟩ := A9 (∑ x, D.hx (ord s) x) (fun a : At s => (cc s θ a : ℂ) • SA D s a) (fun a => (cc s θ a : ℂ) • Wh D s a) (fun a => (cc s θ a : ℂ) • D.offX (XA s a) (Wh D s a))
    (fun p : At s × At s => (cl s θ (p2 s p) : ℂ) • (S2h D s p).2) (fun p => (cl s θ (p2 s p) : ℂ) • D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) ε
    (by rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => a1 a)
    (by rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => a2 a)
  refine ⟨x, y, fun i j => ?_, fun i j => ?_, e⟩
  · have := hx.mapL (ent i j)
    convert this using 2 with q
    exact (congrFun (congrFun (t_ser1 hD s θ ε q.1 q.2.2 q.2.1) i) j).symm
  · have := hy.mapL (ent i j)
    convert this using 2 with q
    exact (congrFun (congrFun (t_ser2 hD s θ ε q.1 q.2) i) j).symm
end nrm
end hops
end FH.PB
#print axioms FH.PB.ser_sum
