/-
Geometric bounds for D.14. Boundary exclusion and the positive level
hypothesis are used separately. Only the former applies to pure boxes.
-/
import FH.QF_Estimate
import FH.X_D14
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

theorem family_of {g : Face → ℝ} {n jmax Jm : ℕ} {w : Fin n → V3_D} {Hb : ℝ} {U : V3_D → V3_D}
    {pure exc : Finset Dq} {κ : Dq → Fin n} (f : FieldOk g w Hb jmax U pure exc κ)
    (hJ : jmax ≤ Jm) (hj : ∀ q ∈ pure ∪ exc, 1 ≤ q.1) :
    Fc3 (pure ∪ exc) Jm ∧ (∀ q ∈ pure, ∀ i, qlo Jm q i ≠ 0 ∧ qhi Jm q i ≠ 2^Jm) := by
  have ixL : ∀ q ∈ pure ∪ exc, ∀ k, K.ix q k < 2 ^ q.1 := fun q hq k => by
    obtain ⟨_,h1,h2,h3⟩ := f.idx q hq
    fin_cases k; exacts [h1,h2,h3]
  have lev := fun q hq => (f.idx q hq).1.trans hJ
  refine ⟨⟨fun q hq => ⟨hj q hq, lev q hq⟩, ixL, f.part⟩, ?_⟩
  intro q hq i
  have u : q ∈ pure ∪ exc := Finset.mem_union_left _ hq
  have b : K.ix q i ≠ 0 ∧ K.ix q i ≠ 2^q.1-1 :=
    ⟨fun z => Finset.disjoint_left.1 f.disj hq (f.bdy q u ⟨i, Or.inl z⟩),
     fun z => Finset.disjoint_left.1 f.disj hq (f.bdy q u ⟨i, Or.inr z⟩)⟩
  have e : (2:ℕ)^Jm = 2^q.1 * 2^(Jm-q.1) := by rw [← pow_add, Nat.add_sub_of_le (lev q u)]
  have ux := ixL q u i
  exact ⟨Nat.mul_ne_zero b.1 (by positivity), fun t => by
    unfold qhi at t
    have := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(Jm-q.1)) (t.trans e)
    omega⟩

variable {Pal : Palette} {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ}
  {k cP a θ : ℝ} {qP m Jm : ℕ} (H : Gn Pal P Q lam v k cP a qP m Jm)
include H

theorem Gn.qsize {q : Dq} (hq : 1 ≤ q.1 ∧ q.1 ≤ Jm) :
    1 + κG k cP Jm ≤ qs Jm m q ∧ 16 * κG k cP Jm ≤ qs Jm m q ∧ qs Jm m q ≤ Q.s := by
  obtain ⟨_,c0,κ0,_,m2,m3,_⟩ := H.basic
  have b := H.B8
  have k1 : 2 * P.B * κG k cP Jm ≤ Q.s / 2 ^ Jm / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith [H.s3]
  have e1 : 16 * κG k cP Jm ≤ m := (show 16 * κG k cP Jm ≤ 2*P.B*κG k cP Jm by
    gcongr; linarith).trans (k1.trans m2)
  have mm : (m:ℝ) ≤ qs Jm m q := le_mul_of_one_le_left (Nat.cast_nonneg m) (one_le_pow₀ (by norm_num))
  refine ⟨by linarith, e1.trans mm, ?_⟩
  have e : (2:ℝ) ^ (Jm - q.1) ≤ 2 ^ Jm / 2 := by
    rw [le_div_iff₀ (by norm_num), ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold qs
  have h1 : (m:ℝ) ≤ Q.s / 2 ^ Jm + cP / 2 := by linarith [(abs_le.1 H.ms).2]
  calc _ ≤ (2:ℝ) ^ Jm / 2 * (Q.s / 2 ^ Jm + cP / 2) := by gcongr
    _ = Q.s / 2 + cP * 2 ^ Jm / 4 := by field_simp; ring
    _ ≤ _ := by linarith [H.s2]

theorem Gn.surf {I : Finset Dq} (hθ : θ ∈ Set.Ico 0 cP) (hI : Fc3 I Jm) :
    (((∑ i ∈ I, (bdC (Vq Q cP qP m Jm (nn' P m) θ i)).card : ℕ)):ℝ) ≤ Csurf (2^Jm) * Q.s^2 := by
  have I1 : (I.card:ℝ) ≤ ((2:ℝ)^Jm)^3 := by exact_mod_cast card_fam hI.fam
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ I, 18 * (2*Q.s)^2 := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, n1,n2,n3,_⟩ := sides H.hm hθ hI hq
      obtain ⟨s1,_,sQ⟩ := H.qsize (hI.j q hq)
      apply bdC_le <;> linarith [(abs_le.1 n1).2, (abs_le.1 n2).2, (abs_le.1 n3).1, (abs_le.1 n3).2]
    _ = (I.card:ℝ) * (18 * (2*Q.s)^2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2:ℝ)^Jm)^3 * (18 * (2*Q.s)^2) := by gcongr
    _ = _ := by unfold Csurf; ring

theorem Gn.qNear {c : DConst} (hc : c.cP = cP) (hk : κG k cP Jm ≤ k)
    (hθ : θ ∈ Set.Ico 0 cP) {I : Finset Dq} (hI : Fc3 I Jm) {q : Dq} (hq : q ∈ I) :
    Near (c.kk k) (Vq Q cP qP m Jm (nn' P m) θ q) := by
  obtain ⟨lat,n1,n2,n3,_⟩ := sides H.hm hθ hI hq
  have c0 := H.basic.2.1
  have h : κG k cP Jm ≤ min k (qs Jm m q / 16 + 2 * c.cP) := by
    refine le_min hk ?_
    rw [hc]; linarith [(H.qsize (hI.j q hq)).2.1]
  exact ⟨lat,n1.trans h,n2.trans h,n3.trans h⟩

end FH.QF
#print axioms FH.QF.family_of
#print axioms FH.QF.Gn.surf
#print axioms FH.QF.Gn.qNear
