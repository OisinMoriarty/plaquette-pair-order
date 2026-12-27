/-
FH.PB_A16d: **(A9), (A11), (A12) for one layer on the torus, letter by letter with tilts**: `layer_id`:
`-Ĥ = -(a_*ε²)⁻¹ H₀ + (letters of degree 1, 2) + (exchange, 1/2 ∑_e) + (series of degree ≥ 3)`, the last an absolutely convergent family. No axioms, no `sorry`.
-/
import FH.PB_A16c
open FH.HX.Pm (bsn_nb nb_t nb_f Bd_ext)
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PB
/-! ## the torus -/
section tor
variable {d : ℕ} (hd : 4 ≤ d)
include hd
lemma tor_ne (e : Bd (FHG.tor d)) : bfs e ≠ bsn e := by
  intro hne; have b := bsn_nb e; rw [← hne] at b; have b : (FHG.tor d).nb e.1.1 e.1.2 = some e.1.1 := b
  cases hj : e.1.2 <;> rw [hj] at b
  · obtain ⟨-, b⟩ := nb_f b
    have : (FHG.tor d).b = d := rfl
    omega
  · obtain ⟨-, b⟩ := nb_t b
    have : (FHG.tor d).a = d := rfl
    omega
lemma tor_ext {e e' : Bd (FHG.tor d)} (h : Xe _ e = Xe _ e') : e = e' := by
  have ha : (FHG.tor d).a = d := rfl
  have hb : (FHG.tor d).b = d := rfl
  have b := bsn_nb e; have b' := bsn_nb e'
  have ne := tor_ne hd e
  have a1 : bfs e ∈ Xe _ e' := by rw [← h]; simp [Xe]
  have a2 : bsn e ∈ Xe _ e' := by rw [← h]; simp [Xe]
  unfold Xe at a1 a2; rw [Finset.mem_insert, Finset.mem_singleton] at a1 a2
  rcases a1 with a1 | a1
  · have a2 : bsn e = bsn e' := a2.resolve_left fun q => ne (a1.trans q.symm)
    refine Bd_ext a1 ?_
    rw [a2, show e.1.1 = e'.1.1 from a1] at b
    cases hj : e.1.2 <;> cases hk : e'.1.2 <;> rw [hj] at b <;> rw [hk] at b' <;> try rfl
    · obtain ⟨c1, c2⟩ := nb_f b; obtain ⟨c3, c4⟩ := nb_t b'; rw [c1] at c4; omega
    · obtain ⟨c1, c2⟩ := nb_t b; obtain ⟨c3, c4⟩ := nb_f b'; rw [c1] at c4; omega
  · have a2 : bsn e = bfs e' := a2.resolve_right fun q => ne (a1.trans q.symm)
    exfalso
    have l1 := e.1.1.1.2; have l2 := e.1.1.2.2; have l3 := e'.1.1.1.2; have l4 := e'.1.1.2.2
    rw [a2] at b; rw [← a1] at b'
    have b : (FHG.tor d).nb e.1.1 e.1.2 = some e'.1.1 := b
    have b' : (FHG.tor d).nb e'.1.1 e'.1.2 = some e.1.1 := b'
    cases hj : e.1.2 <;> cases hk : e'.1.2 <;> rw [hj] at b <;> rw [hk] at b'
    · obtain ⟨c1, c2⟩ := nb_f b; obtain ⟨c3, c4⟩ := nb_f b'; omega
    · obtain ⟨c1, c2⟩ := nb_f b; obtain ⟨c3, c4⟩ := nb_t b'; rw [c1] at c4; omega
    · obtain ⟨c1, c2⟩ := nb_t b; obtain ⟨c3, c4⟩ := nb_f b'; rw [c1] at c4; omega
    · obtain ⟨c1, c2⟩ := nb_t b; obtain ⟨c3, c4⟩ := nb_t b'; omega
lemma tor_two : ∃ u w : (FHG.tor d).V, u ≠ w ∧ ord _ u = 0 ∧ ord _ w = 1 := by
  have ha : (FHG.tor d).a = d := rfl
  have hb : (FHG.tor d).b = d := rfl
  refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by simp [ord], by simp [ord]⟩
  intro h; have := congrArg (fun p => (p.2 : ℕ)) h; simp at this
end tor

/-! ## families of matrices -/
section fam
variable {m n : Type*}
lemma mat_sum {ι : Type*} {f : ι → Matrix m n ℂ} {x : Matrix m n ℂ} (h : ∀ i j, HasSum (fun k => f k i j) (x i j)) : HasSum f x := Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => h i j
/-- a family carried by the image of a finite type -/
lemma fin_car {ι κ M : Type*} [Fintype κ] [AddCommMonoid M] [TopologicalSpace M] {f : ι → M} (g : κ → ι) (hg : Function.Injective g) (h : ∀ i, i ∉ Set.range g → f i = 0) : HasSum f (∑ k, f (g k)) :=
  (hg.hasSum_iff h).1 (hasSum_fintype _)
end fam

section lay
variable {D : Local} (hD : D.Good) (s : FHG.Shape) (θ : Bd s → ℝ) (ε : ℝ)
/-- terms of the series with powers and tilts -/
def G1 (D : Local) (p : At s × List (At s) × List (At s × At s)) : M1 s :=
  ((ε ^ (p.2.1.length + 2 * p.2.2.length + 1) * cl s θ (p.1 :: p.2.1 ++ p.2.2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser1 D s p.1 p.2.1 p.2.2).2
def G2 (D : Local) (p : (At s × At s) × List (At s × At s)) : M1 s :=
  ((ε ^ (2 * (p.2.length + 1)) * cl s θ (p.1.1 :: p.1.2 :: p.2.flatMap fun q => [q.1, q.2]) : ℝ) : ℂ) • (ser2 D s p.1 p.2).2
lemma G1_1 (a : At s) : G1 s θ ε D (a, [], []) = ((ε * cc s θ a : ℝ) : ℂ) • (Wh D s a - D.offX (XA s a) (Wh D s a)) := by
  unfold G1 ser1 nst; simp [cl]
lemma G1_2 (a a' : At s) : G1 s θ ε D (a, [a'], []) = ((ε ^ 2 * cl s θ (p2 s (a', a)) : ℝ) : ℂ) • (A2h D s a' a).2 := by
  unfold G1 ser1 nst A2h p2
  have : (((1 + 1 : ℕ) : ℂ))⁻¹ = 1 / 2 := by norm_num
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil, List.flatMap_nil, List.append_nil, Nat.factorial, zero_add, mul_one, Nat.cast_one, inv_one, one_smul, mul_zero, add_zero, this, cl_cons, cl_nil]
  congr 2; ring
lemma G2_1 (p : At s × At s) : G2 s θ ε D (p, []) = -(((ε ^ 2 * cl s θ (p2 s p) : ℝ) : ℂ) • D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) := by
  unfold G2 ser2 nst p2; simp
include hD
/-- the series of degree at least 3 -/
theorem high : ∃ z₁ z₂ : M1 s, HasSum (fun p => if 3 ≤ p.2.1.length + 2 * p.2.2.length + 1 then G1 s θ ε D p else 0) z₁ ∧ HasSum (fun p => if p.2.length = 0 then 0 else G2 s θ ε D p) z₂ ∧
    z₁ + z₂ + (∑ a, ((ε * cc s θ a : ℝ) : ℂ) • (Wh D s a - D.offX (XA s a) (Wh D s a))) + (∑ p : At s × At s, ((ε ^ 2 * cl s θ (p2 s p) : ℝ) : ℂ) • ((A2h D s p.1 p.2).2 - D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2)) =
    gU D (ord s) bfs bsn θ ε * gHel D (ord s) bfs bsn θ ε * gV D (ord s) bfs bsn θ ε - ∑ x, D.hx (ord s) x := by
  obtain ⟨x, y, hx, hy, e⟩ := ser_sum hD s θ ε
  have hx' : HasSum (G1 s θ ε D) x := by
    have h := mat_sum hx
    let κ : (At s × List (At s) × List (At s × At s)) ≃ (At s × List (At s × At s) × List (At s)) := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)
    exact κ.hasSum_iff.2 h
  have hy' : HasSum (G2 s θ ε D) y := mat_sum hy
  have l1 : HasSum (fun p : At s × List (At s) × List (At s × At s) => if p.2.1.length + 2 * p.2.2.length + 1 = 1 then G1 s θ ε D p else 0) (∑ a : At s, G1 s θ ε D (a, [], [])) := by
    refine fin_car (fun a => (a, [], [])) (fun a b h => congrArg Prod.fst h) fun p hp => if_neg fun h => hp ⟨p.1, ?_⟩
    obtain ⟨a, l, l'⟩ := p; have h1 : l = [] := List.length_eq_zero_iff.1 (by dsimp only at h; omega); have h2 : l' = [] := List.length_eq_zero_iff.1 (by dsimp only at h; omega)
    rw [h1, h2]
  have l2 : HasSum (fun p : At s × List (At s) × List (At s × At s) => if p.2.1.length + 2 * p.2.2.length + 1 = 2 then G1 s θ ε D p else 0) (∑ q : At s × At s, G1 s θ ε D (q.2, [q.1], [])) := by
    refine fin_car (fun q : At s × At s => (q.2, [q.1], [])) (fun a b h => ?_) fun p hp => if_neg fun h => hp ?_
    · simp only [Prod.mk.injEq, List.cons.injEq, and_true] at h; exact Prod.ext h.2 h.1
    · obtain ⟨a, l, l'⟩ := p; have h1 : l.length = 1 := by dsimp only at h; omega
      have h2 : l' = [] := List.length_eq_zero_iff.1 (by dsimp only at h; omega)
      obtain ⟨a', ha⟩ := List.length_eq_one_iff.1 h1
      exact ⟨(a', a), by rw [ha, h2]⟩
  have l3 : HasSum (fun p : (At s × At s) × List (At s × At s) => if p.2.length = 0 then G2 s θ ε D p else 0) (∑ q : At s × At s, G2 s θ ε D (q, [])) := by
    refine fin_car (fun q => (q, [])) (fun a b h => congrArg Prod.fst h) fun p hp => if_neg fun h => hp ⟨p.1, ?_⟩
    obtain ⟨a, l⟩ := p; have h : l.length = 0 := h; rw [List.length_eq_zero_iff.1 h]
  refine ⟨x - (∑ a : At s, G1 s θ ε D (a, [], [])) - ∑ q : At s × At s, G1 s θ ε D (q.2, [q.1], []), y - ∑ q : At s × At s, G2 s θ ε D (q, []), ?_, ?_, ?_⟩
  · convert (hx'.sub l1).sub l2 using 2 with p
    split_ifs <;> first | omega | simp
  · convert hy'.sub l3 using 2 with p
    split_ifs <;> simp
  · have h3 : gU D (ord s) bfs bsn θ ε * gHel D (ord s) bfs bsn θ ε * gV D (ord s) bfs bsn θ ε - ∑ x, D.hx (ord s) x = x + y := by
      have w : ∑ a, (cc s θ a : ℂ) • Wh D s a = ∑ e, gW D (ord s) bfs bsn θ e := by rw [sum_at]; exact Finset.sum_congr rfl fun e _ => gW_h s θ e
      rw [e, gS1_h, gS2_h hD, w]; unfold gU gV gHel; simp only [mul_assoc]
    rw [h3]; simp only [G1_1, G1_2, G2_1, smul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; abel
omit hD in
lemma A_off (X : Finset s.V) (A : M1 s) : A - D.offX X A = D.QX X * A * D.QX X + D.PX X * A * D.PX X := by unfold Local.offX Local.QX; noncomm_ring
end lay

/-- **one layer** -/
theorem layer_id {D : Local} (hD : D.Good) {d : ℕ} (hd : 4 ≤ d) (θ : Bd (FHG.tor d) → ℝ) {ε : ℝ} (e0 : 0 < ε) : ∃ z₁ z₂ : M1 (FHG.tor d),
    HasSum (fun p => if 3 ≤ p.2.1.length + 2 * p.2.2.length + 1 then G1 (FHG.tor d) θ ε D p else 0) z₁ ∧ HasSum (fun p => if p.2.length = 0 then 0 else G2 (FHG.tor d) θ ε D p) z₂ ∧
    -gH D (ord _) bfs bsn θ ε = (-(D.aStar * ε ^ 2)⁻¹ : ℂ) • (∑ x, D.hx (ord _) x) + ∑ a, ((-(D.aStar * ε)⁻¹ : ℂ) * cc _ θ a) • (D.QX (XA _ a) * Wh D _ a * D.QX (XA _ a)) +
      ∑ p : At (FHG.tor d) × At (FHG.tor d), ((-(D.aStar : ℂ)⁻¹) * cl _ θ (p2 _ p)) • (D.QX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.QX (A2h D _ p.1 p.2).1) +
      ∑ e, ((D.aStar : ℂ)⁻¹) • (D.QX (Xe _ e) * phE _ D e * D.QX (Xe _ e)) + (1/2:ℂ) • ∑ e, ((Real.exp (θ e) : ℂ) • Mb _ D e + (Real.exp (-θ e) : ℂ) • (Mb _ D e)ᴴ) +
      (-(D.aStar * ε ^ 2)⁻¹ : ℂ) • (z₁ + z₂) := by
  obtain ⟨z₁, z₂, h1, h2, h⟩ := high hD (FHG.tor d) θ ε
  refine ⟨z₁, z₂, h1, h2, ?_⟩
  obtain ⟨u, w, huw, o0, o1⟩ := tor_two hd
  have p1 : ∀ a : At (FHG.tor d), Wh D _ a - D.offX (XA _ a) (Wh D _ a) = D.QX (XA _ a) * Wh D _ a * D.QX (XA _ a) := fun a => by
    rw [A_off, PWhP hD _ a (tor_ne hd a.1), add_zero]
  have p2' : ∑ p : At (FHG.tor d) × At (FHG.tor d), (cl _ θ (p2 _ p) : ℂ) • (D.PX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.PX (A2h D _ p.1 p.2).1) =
      ∑ e, (phE _ D e - D.QX (Xe _ e) * phE _ D e * D.QX (Xe _ e) + (D.Js:ℂ) • ((Real.exp (θ e) : ℂ) • Mb _ D e + (Real.exp (-θ e) : ℂ) • (Mb _ D e)ᴴ)) := by
    have k : ∀ e e' : Bd (FHG.tor d), ∑ q : Q4, ∑ q' : Q4, (cl _ θ (p2 _ ((e, q), (e', q'))) : ℂ) • (D.PX (A2h D _ (e, q) (e', q')).1 * (A2h D _ (e, q) (e', q')).2 * D.PX (A2h D _ (e, q) (e', q')).1) =
        D.PX (Xe _ e ∪ Xe _ e') * gA2 D (ord _) bfs bsn θ e e' * D.PX (Xe _ e ∪ Xe _ e') := fun e e' => by
      rw [← gA2_h hD]; simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]; rfl
    rw [Fintype.sum_prod_type, sum_at]; refine Finset.sum_congr rfl fun e _ => ?_
    have h0 : ∀ q : Q4, ∑ a' : At (FHG.tor d), (cl _ θ (p2 _ ((e, q), a')) : ℂ) • (D.PX (A2h D _ (e, q) a').1 * (A2h D _ (e, q) a').2 * D.PX (A2h D _ (e, q) a').1) =
        ∑ e' : Bd (FHG.tor d), ∑ q' : Q4, (cl _ θ (p2 _ ((e, q), (e', q'))) : ℂ) • (D.PX (A2h D _ (e, q) (e', q')).1 * (A2h D _ (e, q) (e', q')).2 * D.PX (A2h D _ (e, q) (e', q')).1) := fun q => sum_at _ _
    simp only [h0]; rw [Finset.sum_comm]; simp only [k]
    rw [Finset.sum_eq_single e (fun e' _ hne => PAP_ne hD _ θ (tor_ne hd e) (tor_ne hd e') fun h => hne (tor_ext hd h).symm) (fun h => absurd (Finset.mem_univ _) h), Finset.union_self]
    exact PAP_eq hD _ θ huw o0 o1 e (tor_ne hd e)
  have ph : (gPhi D bfs bsn : M1 (FHG.tor d)) = ∑ e, phE _ D e := rfl
  have hU : gU D (ord _) bfs bsn θ ε * gHel D (ord _) bfs bsn θ ε * gV D (ord _) bfs bsn θ ε = z₁ + z₂ + (∑ a, ((ε * cc _ θ a : ℝ) : ℂ) • (D.QX (XA _ a) * Wh D _ a * D.QX (XA _ a))) +
      (∑ p : At (FHG.tor d) × At (FHG.tor d), ((ε ^ 2 * cl _ θ (p2 _ p) : ℝ) : ℂ) • (D.QX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.QX (A2h D _ p.1 p.2).1)) +
      ((ε ^ 2 : ℝ) : ℂ) • ∑ p : At (FHG.tor d) × At (FHG.tor d), (cl _ θ (p2 _ p) : ℂ) • (D.PX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.PX (A2h D _ p.1 p.2).1) + ∑ x, D.hx (ord _) x := by
    rw [← sub_eq_iff_eq_add, ← h]; simp only [p1, A_off, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Complex.ofReal_mul]; abel
  unfold gH; rw [hU, p2', ph]
  have a0 := aStar_pos hD
  have aJ : (D.aStar : ℂ) = -2 * D.Js := by
    have : D.aStar = -2 * D.Js := by unfold Local.aStar; rw [abs_of_neg (by linarith [hD.Jval.2])]; ring
    rw [this]; push_cast; ring
  have an : (D.aStar : ℂ) ≠ 0 := by exact_mod_cast a0.ne'
  have en : (ε : ℂ) ≠ 0 := by exact_mod_cast e0.ne'
  have jn : (D.Js : ℂ) ≠ 0 := fun h => an (by rw [aJ, h, mul_zero])
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  have s1 : ∑ a, ((-(D.aStar * ε)⁻¹ : ℂ) * cc _ θ a) • (D.QX (XA _ a) * Wh D _ a * D.QX (XA _ a)) = (-((D.aStar * ε ^ 2)⁻¹) : ℂ) • ∑ a, ((ε * cc _ θ a : ℝ) : ℂ) • (D.QX (XA (FHG.tor d) a) * Wh D _ a * D.QX (XA _ a)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]; congr 1; push_cast; field_simp
  have s2 : ∑ p : At (FHG.tor d) × At (FHG.tor d), ((-(D.aStar : ℂ)⁻¹) * cl _ θ (p2 _ p)) • (D.QX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.QX (A2h D _ p.1 p.2).1) =
      (-((D.aStar * ε ^ 2)⁻¹) : ℂ) • ∑ p : At (FHG.tor d) × At (FHG.tor d), ((ε ^ 2 * cl _ θ (p2 _ p) : ℝ) : ℂ) • (D.QX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.QX (A2h D _ p.1 p.2).1) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]; congr 1; push_cast; field_simp
  rw [s1, s2]
  generalize (∑ a, ((ε * cc _ θ a : ℝ) : ℂ) • (D.QX (XA (FHG.tor d) a) * Wh D _ a * D.QX (XA _ a))) = Y1
  generalize (∑ p : At (FHG.tor d) × At (FHG.tor d), ((ε ^ 2 * cl _ θ (p2 _ p) : ℝ) : ℂ) • (D.QX (A2h D _ p.1 p.2).1 * (A2h D _ p.1 p.2).2 * D.QX (A2h D _ p.1 p.2).1)) = Y2
  generalize (∑ x, D.hx (ord (FHG.tor d)) x) = Y3
  generalize (∑ e, phE (FHG.tor d) D e) = Y4
  generalize (∑ e, D.QX (Xe (FHG.tor d) e) * phE _ D e * D.QX (Xe _ e)) = Y5
  generalize (∑ e, (Real.exp (θ e) : ℂ) • Mb (FHG.tor d) D e) = Y6
  generalize (∑ e, (Real.exp (-θ e) : ℂ) • (Mb (FHG.tor d) D e)ᴴ) = Y7
  push_cast
  rw [aJ]
  match_scalars <;> field_simp <;> ring
end FH.PB
#print axioms FH.PB.layer_id
