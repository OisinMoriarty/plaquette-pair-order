/-
FH.PB_A16c: **one layer**: the hop sums are the tilted `S₁, S₂, A₂` of FH.P_Geo (`gS1_h`, `gS2_h`, `gA2_h`); `P A₂(e,e') P = 0` for two bonds and
`P A₂(e,e) P = φ_e - Q φ_e Q + J_* (e^{θ} b†_y b_x + e^{-θ} b†_x b_y)` for one bond, with tilts (A11), (A12). No axioms, no `sorry`.
-/
import FH.PB_A16b
import FH.HX_TZO
open FH.HI.Local (o2)
open FH.HX.Pm (E)
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PB
section loc
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S]
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
include hD
lemma cn2 (s : Loc) : ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ) * D.v2 s = 0 := by
  by_cases h : D.v2 s = 0
  · simp [h]
  · rw [(hD.two s h).1, (hD.two s h).2]; norm_num
lemma cn4 (s : Loc) : ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ) * D.v4 s = D.v4 s := by
  by_cases h : D.v4 s = 0
  · simp [h]
  · rw [(hD.four s h).1, (hD.four s h).2]; norm_num
lemma qq_p (x : S) : (qq x : MM) * D.pS x = (D.bF x)ᴴ * D.bF x ∧ D.pS x * (qq x : MM) = (D.bF x)ᴴ * D.bF x := by
  unfold qq Local.pS Local.bF
  rw [emb_star, emb_mul, emb_mul, emb_mul, kb_star, k22 hD]
  constructor
  · congr 1; ext s t; rw [diagonal_mul]; show _ * ((D.v2 s : ℂ) * D.v2 t + D.v4 s * D.v4 t) = (D.v4 s : ℂ) * D.v4 t
    linear_combination (D.v2 t : ℂ) * cn2 hD s + (D.v4 t : ℂ) * cn4 hD s
  · congr 1; ext s t; rw [mul_diagonal]; show ((D.v2 s : ℂ) * D.v2 t + D.v4 s * D.v4 t) * _ = (D.v4 s : ℂ) * D.v4 t
    linear_combination (D.v2 s : ℂ) * cn2 hD t + (D.v4 s : ℂ) * cn4 hD t
lemma qq_P {x y : S} (ne : x ≠ y) : (qq x + qq y) * (D.PX {x,y} : MM) = ((D.bF x)ᴴ * D.bF x + (D.bF y)ᴴ * D.bF y) * D.PX {x,y} ∧ D.PX {x,y} * (qq x + qq y) = (qq x + qq y) * (D.PX {x,y} : MM) := by
  rw [P2g hD ne]
  have bbp : ∀ x : S, (D.bF x)ᴴ * D.bF x * D.pS x = ((D.bF x)ᴴ * D.bF x : MM) := fun x => by rw [mul_assoc, b_p hD]
  obtain ⟨a1, a2⟩ := qq_p hD (S := S) x; obtain ⟨b1, b2⟩ := qq_p hD (S := S) y
  exact alg_n a1 a2 b1 b2 (bbp x) (bbp y) (emb_comm ne _ _) (emb_comm ne.symm _ _) (emb_comm ne _ _)
end loc

section one
variable {D : Local} (hD : D.Good) (s : FHG.Shape) (θ : Bd s → ℝ)
abbrev Q4 := Bool × Bool
lemma sum_at {M : Type*} [AddCommMonoid M] (f : At s → M) : ∑ a, f a = ∑ e : Bd s, ∑ q : Q4, f (e, q) := Fintype.sum_prod_type _
lemma gW_h (e : Bd s) : ∑ q : Q4, (cc s θ (e, q) : ℂ) • Wh D s (e, q) = gW D (ord s) bfs bsn θ e := (gW_hops D s θ e).symm
lemma gS1e_h (e : Bd s) : ∑ q : Q4, (cc s θ (e, q) : ℂ) • SA D s (e, q) = gS1e D (ord s) bfs bsn θ e := by
  unfold gS1e; rw [← gW_h, SX_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [SX_smul]; rfl
lemma gB_h (e : Bd s) : ∑ q : Q4, (cc s θ (e, q) : ℂ) • Bh s D (e, q) = gB D (ord s) bfs bsn θ e := by
  unfold gB; rw [← gW_h, offX_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [offX_smul]; unfold Bh; rw [smul_sub, smul_comm]; rfl
lemma gS1_h : ∑ a, (cc s θ a : ℂ) • SA D s a = gS1 D (ord s) bfs bsn θ := by rw [sum_at]; exact Finset.sum_congr rfl fun e _ => gS1e_h s θ e
include hD
lemma gA2_h (e e' : Bd s) : ∑ q : Q4, ∑ q' : Q4, (cl s θ (p2 s ((e, q), (e', q'))) : ℂ) • (A2h D s (e, q) (e', q')).2 = gA2 D (ord s) bfs bsn θ e e' := by
  have h : ∀ q q' : Q4, (cl s θ (p2 s ((e, q), (e', q'))) : ℂ) • (A2h D s (e, q) (e', q')).2 =
      ((cc s θ (e, q) : ℂ) • SA D s (e, q)) * ((cc s θ (e', q') : ℂ) • Bh s D (e', q')) - ((cc s θ (e', q') : ℂ) • Bh s D (e', q')) * ((cc s θ (e, q) : ℂ) • SA D s (e, q)) := fun q q' => by
    rw [(A2h_Al hD s _ _).2]; unfold p2; rw [cl_cons, cl_cons, cl_nil, mul_one, smul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; push_cast; rw [mul_comm (cc s θ (e', q') : ℂ)]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold gA2; rw [gS1e_h, gB_h]
lemma gS2_h : ∑ p : At s × At s, (cl s θ (p2 s p) : ℂ) • (S2h D s p).2 = gS2 D (ord s) bfs bsn θ := by
  rw [Fintype.sum_prod_type, sum_at]; unfold gS2; refine Finset.sum_congr rfl fun e _ => ?_
  have h0 : ∀ q : Q4, ∑ a' : At s, (cl s θ (p2 s ((e, q), a')) : ℂ) • (S2h D s ((e, q), a')).2 = ∑ e' : Bd s, ∑ q' : Q4, (cl s θ (p2 s ((e, q), (e', q'))) : ℂ) • (S2h D s ((e, q), (e', q'))).2 := fun q => sum_at s _
  simp only [h0]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ => ?_
  split_ifs with h
  · rw [← gA2_h hD, SX_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [SX_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
    rw [SX_smul]; rfl
  · refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    have hd : Disjoint (XA s (e, q)) (XA s (e', q')) := by rw [Finset.disjoint_iff_inter_eq_empty]; exact Finset.not_nonempty_iff_eq_empty.1 h
    have : (S2h D s ((e, q), (e', q'))).2 = 0 := by
      show D.SX (ord s) _ (A2h D s (e, q) (e', q')).2 = 0
      rw [show (A2h D s (e, q) (e', q')).2 = 0 from if_pos hd, SX_zero]
    rw [this, smul_zero]
/-! parity -/
omit hD in
lemma Wh_grs (a : At s) (z : s.V) : FH.AR.Gr (Zz z) (sz (bfs a.1) z * sz (bsn a.1) z) (Wh D s a) := by unfold Wh; exact Wh_gr' _ _ _
omit hD in
lemma gW_gr (e : Bd s) (z : s.V) : FH.AR.Gr (Zz z) (sz (bfs e) z * sz (bsn e) z) (gW D (ord s) bfs bsn θ e) := by
  rw [← gW_h]; exact FH.AR.Gr.sum _ fun q _ => FH.AR.Gr.smul _ (Wh_grs s (e, q) z)
omit hD in
lemma sz_Xe {e : Bd s} (ne : bfs e ≠ bsn e) (z : s.V) : sz (bfs e) z * sz (bsn e) z = if z ∈ Xe s e then -1 else 1 := by
  unfold sz Xe; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : bfs e = z
  · subst h1; rw [if_pos rfl, if_neg (Ne.symm ne), if_pos (Or.inl rfl)]; ring
  · by_cases h2 : bsn e = z
    · subst h2; rw [if_neg h1, if_pos rfl, if_pos (Or.inr rfl)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (by rintro (h | h); exacts [h1 h.symm, h2 h.symm])]; ring
lemma PWhP (a : At s) (ne : bfs a.1 ≠ bsn a.1) : D.PX (XA s a) * Wh D s a * D.PX (XA s a) = 0 := by
  have m : bfs a.1 ∈ XA s a := by simp [XA]
  have g := Wh_grs (D := D) s a (bfs a.1)
  rw [sz_Xe s ne, if_pos (show bfs a.1 ∈ Xe s a.1 by simp [Xe])] at g
  exact FH.AR.Gr.vanish g (PX_Z hD m).1 (PX_Z hD m).2
lemma PAP_ne {e e' : Bd s} (n1 : bfs e ≠ bsn e) (n2 : bfs e' ≠ bsn e') (h : Xe s e ≠ Xe s e') : D.PX (Xe s e ∪ Xe s e') * gA2 D (ord s) bfs bsn θ e e' * D.PX (Xe s e ∪ Xe s e') = 0 := by
  obtain ⟨z, hz, hs⟩ : ∃ z ∈ Xe s e ∪ Xe s e', (sz (bfs e) z * sz (bsn e) z) * (sz (bfs e') z * sz (bsn e') z) = -1 := by
    by_contra hc; push_neg at hc
    apply h; ext z
    by_cases h1 : z ∈ Xe s e <;> by_cases h2 : z ∈ Xe s e'
    · simp [h1, h2]
    · exact absurd (by rw [sz_Xe s n1, sz_Xe s n2, if_pos h1, if_neg h2]; ring) (hc z (Finset.mem_union_left _ h1))
    · exact absurd (by rw [sz_Xe s n1, sz_Xe s n2, if_neg h1, if_pos h2]; ring) (hc z (Finset.mem_union_right _ h2))
    · simp [h1, h2]
  have a : FH.AR.Gr (Zz z) (sz (bfs e) z * sz (bsn e) z) (gS1e D (ord s) bfs bsn θ e) := SX_gr hD (gW_gr s θ e z)
  have b : FH.AR.Gr (Zz z) (sz (bfs e') z * sz (bsn e') z) (gB D (ord s) bfs bsn θ e') := FH.AR.Gr.sub (gW_gr s θ e' z) (FH.AR.Gr.smul _ (offX_gr hD (gW_gr s θ e' z)))
  have ab := FH.AR.Gr.mul a b; have ba := FH.AR.Gr.mul b a
  rw [mul_comm (sz (bfs e') z * sz (bsn e') z)] at ba
  have g := FH.AR.Gr.sub ab ba; rw [hs] at g
  exact FH.AR.Gr.vanish g (PX_Z hD hz).1 (PX_Z hD hz).2
/-! tilt by conjugation -/
omit hD in
lemma tj_Wh (a : At s) (ne : bfs a.1 ≠ bsn a.1) (t : ℝ) : tj (bsn a.1) t (Wh D s a) = (Real.exp (t * dA s a) : ℂ) • Wh D s a := by
  refine tj_sh fun u v h => ?_
  unfold Wh at h; rw [Matrix.neg_apply, neg_ne_zero, Matrix.sum_apply] at h
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  have h := right_ne_zero_of_mul h
  unfold dA
  split_ifs at h with hd
  · have := hop_nup ne i j a.2.1 u v h
    rw [this]; cases a.2.1 <;> simp [hd]
  · rw [conjTranspose_apply, star_ne_zero] at h
    have := hop_nup ne i j a.2.1 v u h
    cases h2 : a.2.1 <;> rw [h2] at this <;> simp [hd] at this ⊢ <;> omega
lemma tj_SX (X : Finset s.V) (y : s.V) (t : ℝ) (A : M1 s) : tj y t (D.SX (ord s) X A) = D.SX (ord s) X (tj y t A) := by
  have a := tj_fix (Tn_PX hD X y t); have b := tj_fix (Tn_RX (D := D) (o := ord s) X y t)
  unfold Local.SX; rw [sub_eq_add_neg, sub_eq_add_neg, tj_add, tj_neg, tj_mul, tj_mul, tj_mul, tj_mul, a, b]
lemma tj_QX (X : Finset s.V) (y : s.V) (t : ℝ) : tj y t (D.QX X : M1 s) = D.QX X := by
  refine tj_fix ?_; unfold Local.QX; rw [mul_sub, sub_mul, Tn_PX hD, mul_one, one_mul]
lemma tj_offX (X : Finset s.V) (y : s.V) (t : ℝ) (A : M1 s) : tj y t (D.offX X A) = D.offX X (tj y t A) := by
  have a := tj_fix (Tn_PX hD X y t); have b := tj_QX hD s X y t
  unfold Local.offX; rw [tj_add, tj_mul, tj_mul, tj_mul, tj_mul, a, b]
omit hD in
lemma tj_gW (e : Bd s) (ne : bfs e ≠ bsn e) : tj (bsn e) (θ e) (gW D (ord s) bfs bsn Pm.z0 e) = gW D (ord s) bfs bsn θ e := by
  rw [← gW_h, ← gW_h, tj_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [tj_smul, tj_Wh s (e, q) ne, smul_smul]; congr 1; unfold cc Pm.z0; simp
lemma tj_A2 (e : Bd s) (ne : bfs e ≠ bsn e) : tj (bsn e) (θ e) (gA2 D (ord s) bfs bsn Pm.z0 e e) = gA2 D (ord s) bfs bsn θ e e := by
  unfold gA2 gS1e gB
  simp only [sub_eq_add_neg, tj_add, tj_neg, tj_mul, tj_smul, tj_SX hD, tj_offX hD, tj_gW s θ e ne]
def phE (D : Local) (e : Bd s) : M1 s := (D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs e) + qq (bsn e))
/-- hopping of a pair -/
def Mb (D : Local) (e : Bd s) : M1 s := (D.bF (bsn e))ᴴ * D.bF (bfs e)
omit hD in
lemma tj_qq (x y : s.V) (t : ℝ) : tj y t (qq x : M1 s) = qq x := by
  refine tj_fix ?_; unfold qq; refine Tn_cm (fun a b h => ?_) _ _ _
  by_cases e : a = b
  · rw [e]
  · exact absurd (diagonal_apply_ne _ e) h
lemma b_nup (x y : s.V) (u v : s.V → Loc) (h : (D.bF x : M1 s) u v ≠ 0) : (nup (u y) : ℤ) = nup (v y) + (if x = y then -1 else 0 : ℤ) := by
  unfold Local.bF at h; rw [emb_entry] at h
  by_cases k : ∀ z, z ≠ x → u z = v z
  · rw [if_pos k] at h; unfold kb at h
    split_ifs with e
    · subst e
      have h2 := hD.two _ (by have := left_ne_zero_of_mul h; exact_mod_cast this)
      have h4 := hD.four _ (by have := right_ne_zero_of_mul h; exact_mod_cast this)
      rw [h2.1, h4.1]; norm_num
    · rw [k y (Ne.symm e)]; simp
  · exact absurd (if_neg k) h
lemma tj_Mb (e : Bd s) (ne : bfs e ≠ bsn e) (t : ℝ) : tj (bsn e) t (Mb s D e) = (Real.exp t : ℂ) • Mb s D e ∧ tj (bsn e) t (Mb s D e)ᴴ = (Real.exp (-t) : ℂ) • (Mb s D e)ᴴ := by
  have k : ∀ u v, (Mb s D e) u v ≠ 0 → (nup (u (bsn e)) : ℤ) = nup (v (bsn e)) + 1 := fun u v h => by
    unfold Mb at h; rw [mul_apply] at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hr; rw [conjTranspose_apply, star_ne_zero] at h1
    have a := b_nup hD s _ (bsn e) _ _ h1; have b := b_nup hD s _ (bsn e) _ _ (right_ne_zero_of_mul hr)
    rw [if_pos rfl] at a; rw [if_neg ne] at b; omega
  constructor
  · rw [tj_sh k]; simp
  · rw [tj_sh (n := -1) fun u v h => by rw [conjTranspose_apply, star_ne_zero] at h; have := k _ _ h; omega]; simp
set_option maxHeartbeats 1000000 in
/-- **(A11), (A12) for one bond with tilt** -/
lemma PAP_eq {u w : s.V} (huw : u ≠ w) (o0 : ord s u = 0) (o1 : ord s w = 1) (e : Bd s) (ne : bfs e ≠ bsn e) : D.PX (Xe s e) * gA2 D (ord s) bfs bsn θ e e * D.PX (Xe s e) =
    phE s D e - D.QX (Xe s e) * phE s D e * D.QX (Xe s e) + (D.Js:ℂ) • ((Real.exp (θ e) : ℂ) • Mb s D e + (Real.exp (-θ e) : ℂ) • (Mb s D e)ᴴ) := by
  have core : D.PX (Xe s e) * gA2 D (ord s) bfs bsn Pm.z0 e e * D.PX (Xe s e) = phE s D e - D.QX (Xe s e) * phE s D e * D.QX (Xe s e) + (D.Js:ℂ) • (Mb s D e + (Mb s D e)ᴴ) := by
    obtain ⟨-, -, r1, r2⟩ := RX_alg hD (o := ord s) (Xe s e)
    have w0 : gW D (ord s) bfs bsn Pm.z0 e = Wop (ord s) D.r (bfs e) (bsn e) := WT_zero _ _ _ _
    have pwp : D.PX (Xe s e) * gW D (ord s) bfs bsn Pm.z0 e * D.PX (Xe s e) = 0 := by
      rw [← gW_h, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_eq_zero fun q _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, show D.PX (Xe s e) * Wh D s (e, q) * D.PX (Xe s e) = 0 from PWhP hD s (e, q) ne, smul_zero]
    have a : D.PX (Xe s e) * gA2 D (ord s) bfs bsn Pm.z0 e e * D.PX (Xe s e) = -(D.PX (Xe s e) * gW D (ord s) bfs bsn Pm.z0 e * D.RX (ord s) (Xe s e) * gW D (ord s) bfs bsn Pm.z0 e * D.PX (Xe s e)) := FH.A.A_4_item1_same (PX_sq hD _) r1 r2 pwp
    have b := edge_gen hD (ord_inj s) huw o0 o1 ne
    obtain ⟨n1, n2⟩ := qq_P hD ne
    have cm : D.PX (Xe s e) * phE s D e = phE s D e * D.PX (Xe s e) := by
      unfold phE; rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; unfold Xe; rw [n2]
    have pp : D.PX (Xe s e) * D.PX (Xe s e) = (D.PX (Xe s e) : M1 s) := PX_sq hD _
    have q : D.QX (Xe s e) * phE s D e * D.QX (Xe s e) = phE s D e - phE s D e * D.PX (Xe s e) := by
      unfold Local.QX; rw [sub_mul, sub_mul, one_mul, cm, mul_sub, mul_one, mul_assoc, mul_sub, mul_one, pp]; simp
    have e3 : phE s D e * D.PX (Xe s e) = (D.v0:ℂ) • D.PX (Xe s e) + (D.f:ℂ) • (((D.bF (bfs e))ᴴ * D.bF (bfs e) + (D.bF (bsn e))ᴴ * D.bF (bsn e)) * D.PX (Xe s e)) := by
      unfold phE; rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]; unfold Xe; rw [n1]
    have mm : (Mb s D e)ᴴ = (D.bF (bfs e))ᴴ * D.bF (bsn e) := by unfold Mb; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [a, q, e3, w0, mm]; unfold Mb
    have b' : ∀ R : M1 s, D.PX {bfs e, bsn e} * (Wop (ord s) D.r (bfs e) (bsn e) * D.RX (ord s) {bfs e, bsn e} * Wop (ord s) D.r (bfs e) (bsn e)) * D.PX {bfs e, bsn e} = R →
        D.PX (Xe s e) * Wop (ord s) D.r (bfs e) (bsn e) * D.RX (ord s) (Xe s e) * Wop (ord s) D.r (bfs e) (bsn e) * D.PX (Xe s e) = R := fun R h => by
      rw [← h]; unfold Xe; simp only [mul_assoc]
    rw [b' _ b]; unfold Xe; simp only [smul_add]; abel
  have pf := tj_fix (Tn_PX hD (Xe s e) (bsn e) (θ e))
  obtain ⟨m1, m2⟩ := tj_Mb hD s e ne (θ e)
  have pt : tj (bsn e) (θ e) (phE s D e) = phE s D e := by
    unfold phE; rw [tj_add, tj_smul, tj_smul, tj_add, tj_qq, tj_qq, tj_fix (by rw [mul_one, one_mul])]
  have := congrArg (tj (bsn e) (θ e)) core
  rw [tj_mul, tj_mul, pf, tj_A2 hD s θ e ne] at this
  rw [this, tj_add, tj_smul, tj_add, m1, m2, sub_eq_add_neg, tj_add, tj_neg, tj_mul, tj_mul, tj_QX hD, pt, ← sub_eq_add_neg]
end one
end FH.PB
#print axioms FH.PB.PAP_eq
#print axioms FH.PB.PAP_ne
#print axioms FH.PB.gS2_h
