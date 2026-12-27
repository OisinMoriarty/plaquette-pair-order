/-
FH.QF_Pb: **a pure cube has the ports of Operation B** (`PortsB`, Theorem D.14). No axioms, no `sorry`.
-/
import FH.QF_Xb
import FH.DX_Torus
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
theorem reg_pl (V : Box) (T : Tile) : T.region V = Set.Ico (pl1 V T.f T.j T.k1) (pl1 V T.f T.j (T.k1 + 1)) ×ˢ Set.Ico (pl2 V T.f T.j T.k2) (pl2 V T.f T.j (T.k2 + 1)) := by
  obtain ⟨f, j, a, b⟩ := T; cases f <;> rfl
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev} {P : Params} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {v : Face → ℝ} {κ r : ℝ} {J : ℕ}
/-- integers minus the background -/
def F0 (G : Gd) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (d : Fin 3) (c : N3) : ℝ := (F d c : ℝ) - if d = 2 then ν * (mS G (c 0) (c 1)).card else 0
theorem ix_nest {N e jj k a : ℕ} (h1 : e ≤ jj) (h2 : jj ≤ N) {p : ℕ → ℝ} {n : ℕ} (hp : Gr p n ℓ) (hn : n = 2 ^ N) (hk : k < 2 ^ e) (ha : a < 2 ^ jj) (g1 : p (k * 2 ^ (N - e)) ≤ p (a * 2 ^ (N - jj))) (g2 : p (a * 2 ^ (N - jj)) < p ((k + 1) * 2 ^ (N - e))) : a / 2 ^ (jj - e) = k := by
  have e1 : (2:ℕ) ^ (N - e) = 2 ^ (jj - e) * 2 ^ (N - jj) := by rw [← pow_add]; congr 1; omega
  have q : ∀ {x y : ℕ}, y ≤ N → x ≤ 2 ^ y → x * 2 ^ (N - y) ≤ n := fun {x y} hy hx => by
    rw [hn]; calc _ ≤ 2 ^ y * 2 ^ (N - y) := Nat.mul_le_mul_right _ hx
      _ = _ := by rw [← pow_add]; congr 1; omega
  have a1 : k * 2 ^ (N - e) ≤ a * 2 ^ (N - jj) := by by_contra hc; exact absurd g1 (not_le.2 (hp.lt (not_le.1 hc) (q (by omega) hk.le)))
  have a2 : a * 2 ^ (N - jj) < (k + 1) * 2 ^ (N - e) := by by_contra hc; exact absurd g2 (not_lt.2 (hp.mono (not_lt.1 hc) (q h2 ha.le)))
  rw [e1, ← mul_assoc] at a1 a2
  have p0 : 0 < 2 ^ (N - jj) := by positivity
  have p1 : 0 < 2 ^ (jj - e) := by positivity
  have b1 := Nat.le_of_mul_le_mul_right a1 p0
  have b2 := lt_of_mul_lt_mul_right a2 (Nat.zero_le _)
  have c1 := (Nat.le_div_iff_mul_le p1).2 b1; have c2 := (Nat.div_lt_iff_lt_mul p1).2 b2; omega
theorem dot_l (d j : Fin 2) (w : Fin 3 → ℝ) : (QG.Fc d j).dot w = ((sg j : ℤ) : ℝ) * w (dE d) := by
  rcases f2 d with rfl | rfl <;> rcases f2 j with rfl | rfl <;> simp [QG.Fc, Face.dot, sg, dE]
theorem pure_ok (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) {fa fb} (Cz : Con Letter.n D lam W fa F) (C2 : Con Letter.par D lam W fb Fp) (z : ∀ c ∈ cel D.G.M, ofl F c = 0) (z2 : ∀ c ∈ cel D.G.M, ofl Fp c = 0)
    {N e m : ℕ} (O : Own D ph sd i N) (hR : D.G.R = 2 ^ (N - e)) (he : e ≤ N) (hin : ∀ k, D.lo i k ≠ 0 ∧ D.hi i k ≠ D.G.M) (hhi : ∀ k, D.hi i k = D.lo i k + 2 ^ e) (hl : lastLevel P.B (sd i) = N) (hs : sd i = 2 ^ e * m) (m0 : 0 < m)
    {a ω : ℝ} {w : V3_D} (hF : ∀ (d : Fin 3) (c : N3), (∀ k ≠ d, D.lo i k ≤ c k ∧ c k < D.hi i k) → c d = D.lo i d ∨ c d = D.hi i d → |F0 D.G P.ν F d c - a * w d * m ^ 2| ≤ ω * a * m ^ 2) :
    PortsB Pal P a ω e w (D.V ph sd i) (rr D ph sd lam W L i) := by
  classical
  have l := S.Fa.lt i hi
  have Vs : (D.V ph sd i).s = sd i := rfl
  obtain ⟨m1, m2⟩ := net_rr S hi Cz C2 z z2
  have inn : ∀ d j, Inn D i d j := fun d j => by
    have := l (dE d); have h := hin (dE d); unfold Inn fp; split_ifs <;> omega
  obtain ⟨w1, w2⟩ := S.pt hi
  have p1 : 0 < D.lo i 2 ∧ D.lo i 2 < D.G.M := by have := l 2; have := hin 2; omega
  have p2 : 0 < D.hi i 2 ∧ D.hi i 2 < D.G.M := by have := l 2; have := hin 2; omega
  have ww : ∀ f : Face, f.temporal = true → ∃ p, 0 < p ∧ p < D.G.M ∧ wf f (rr D ph sd lam W L i) = sW D.G Pal P.ν F Fp p ∧ p = (if f = .thi then D.hi i 2 else D.lo i 2) := fun f hf => by
    cases f <;> simp [Face.temporal] at hf
    · exact ⟨_, p1.1, p1.2, w1.trans (S.w _ p1.1 p1.2), by simp⟩
    · exact ⟨_, p2.1, p2.2, w2.trans (S.w _ p2.1 p2.2), by simp⟩
  refine ⟨⟨wf_rr S.G S.Fa S.T S.L S.R hi, half_rr S.R i, fun T hT hf => ?_, fun T hT hf => ?_, ?_, m1, m2⟩, ?_⟩
  · rw [Vs, hl] at hT
    obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT
    obtain ⟨f, j, a', b'⟩ := T; simp only at h1 h2 h3 hf; subst h1
    obtain ⟨d, j', rfl⟩ := face_Fc hf
    exact O.lat S hi (inn d j') h2 h3
  · rw [Vs, hl] at hT
    obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT
    obtain ⟨f, j, a', b'⟩ := T; simp only at h1 h2 h3 hf; subst h1
    obtain ⟨p, q1, q2, q3, -⟩ := ww f hf
    have := O.tem S hi hf q1 q2 q3 h2 h3
    have e : wf f (rr D ph sd lam W L i) = if f = .tlo then (rr D ph sd lam W L i).wlo else (rr D ph sd lam W L i).whi := by
      cases f <;> simp [Face.temporal] at hf <;> rfl
    rw [e] at this; exact this
  · refine site_rr S hi le_rfl fun κ' b hb hc => ?_
    obtain ⟨d, j', h⟩ := face_Fc ((S.R.wf b hb).2.2.2.1 (S.R.half b hb)).1
    have := ((inh_iff S.G S.Fa S.R hb h hi).1 hc).1
    have h2 := inn d j'; unfold Inn at h2; rw [this] at h2
    unfold ep at h2; split_ifs at h2 <;> omega
  · have m0' : (0:ℝ) < m := by exact_mod_cast m0
    have key : ∀ T : Tile, ∃ u : ℝ, T ∈ tilesAt e → |u - a * T.f.dot w| ≤ ω * a ∧ ∀ T' ∈ allTiles P.B (D.V ph sd i), T'.f = T.f → e ≤ T'.j → T'.region (D.V ph sd i) ⊆ T.region (D.V ph sd i) → |flux P (D.V ph sd i) (rr D ph sd lam W L i) T' - u * T'.width (D.V ph sd i) ^ 2| ≤ 4 := fun T => by
      by_cases hT : T ∈ tilesAt e
      swap; · exact ⟨0, fun h => absurd h hT⟩
      obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT
      obtain ⟨f, j, k1, k2⟩ := T; simp only at h1 h2 h3; subst h1
      -- nesting
      have nest : ∀ T' ∈ allTiles P.B (D.V ph sd i), T'.f = f → j ≤ T'.j → T'.region (D.V ph sd i) ⊆ (⟨f, j, k1, k2⟩ : Tile).region (D.V ph sd i) → T'.j ≤ N ∧ T'.k1 < 2 ^ T'.j ∧ T'.k2 < 2 ^ T'.j ∧ T'.k1 / 2 ^ (T'.j - j) = k1 ∧ T'.k2 / 2 ^ (T'.j - j) = k2 := fun T' hT' hf hj hreg => by
        obtain ⟨a1, a2⟩ := mem_allTiles hT'; obtain ⟨-, a3, a4⟩ := mem_tilesAt_D.1 a2
        rw [Vs, hl] at a1
        obtain ⟨f', jj, a', b'⟩ := T'; simp only at hf hj a1 a3 a4 ⊢; subst hf
        have g1 := Ap_g S.G S.Fa hi (ax1 f'); have g2 := Ap_g S.G S.Fa hi (ax2 f')
        have P1 := O.pl f' jj a1; have P2 := O.pl f' j he
        have pp : (0:ℕ) < 2 ^ (N - jj) := by positivity
        have qq : ∀ {x : ℕ}, x < 2 ^ jj → (x + 1) * 2 ^ (N - jj) ≤ 2 ^ N := fun {x} hx => by
          calc _ ≤ 2 ^ jj * 2 ^ (N - jj) := Nat.mul_le_mul_right _ hx
            _ = _ := by rw [← pow_add]; congr 1; omega
        have mem : (Ap D i (ax1 f') (a' * 2 ^ (N - jj)), Ap D i (ax2 f') (b' * 2 ^ (N - jj))) ∈ (⟨f', jj, a', b'⟩ : Tile).region (D.V ph sd i) := by
          rw [reg_pl]; simp only [Set.mem_prod, Set.mem_Ico]
          rw [(P1 a' a3.le).1, (P1 (a' + 1) a3).1, (P1 b' a4.le).2, (P1 (b' + 1) a4).2]
          exact ⟨⟨le_rfl, g1.lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pp) (by rw [O.nn']; exact qq a3)⟩, le_rfl, g2.lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pp) (by rw [O.nn']; exact qq a4)⟩
        have mem := hreg mem
        rw [reg_pl] at mem; simp only [Set.mem_prod, Set.mem_Ico] at mem
        rw [(P2 k1 h2.le).1, (P2 (k1 + 1) h2).1, (P2 k2 h3.le).2, (P2 (k2 + 1) h3).2] at mem
        exact ⟨a1, a3, a4, ix_nest hj a1 g1 (O.nn' _) h2 a3 mem.1.1 mem.1.2, ix_nest hj a1 g2 (O.nn' _) h3 a4 mem.2.1 mem.2.2⟩
      have wd : ∀ T' : Tile, j ≤ T'.j → ∀ X : ℝ, X / m ^ 2 * T'.width (D.V ph sd i) ^ 2 = X / (2 ^ (T'.j - j)) ^ 2 := fun T' hj X => by
        unfold Tile.width; rw [Vs, hs, show T'.j = j + (T'.j - j) by omega, pow_add, Nat.add_sub_cancel_left]; field_simp
      have cl : ∀ {X y : ℝ}, |X - a * y * m ^ 2| ≤ ω * a * m ^ 2 → |X / m ^ 2 - a * y| ≤ ω * a := fun {X y} h => by
        have : X / m ^ 2 - a * y = (X - a * y * m ^ 2) / m ^ 2 := by field_simp
        rw [this, abs_div, abs_of_pos (show (0:ℝ) < (m:ℝ) ^ 2 by positivity), div_le_iff₀ (by positivity)]; exact h
      by_cases hf : f.temporal = true
      · obtain ⟨p, q1, q2, q3, q4⟩ := ww f hf
        set X := u2 D.G P.ν F p (D.lo i 0 + k1) (D.lo i 1 + k2) with hX
        have sgn : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
        refine ⟨(if f = .thi then 1 else -1) * (X / m ^ 2), fun _ => ⟨?_, fun T' hT' hf' hj hreg => ?_⟩⟩
        · have b := hF 2 ![D.lo i 0 + k1, D.lo i 1 + k2, p] (fun k hk => by
            have a0 := hhi 0; have a1 := hhi 1
            fin_cases k
            · show D.lo i 0 ≤ D.lo i 0 + k1 ∧ D.lo i 0 + k1 < D.hi i 0; omega
            · show D.lo i 1 ≤ D.lo i 1 + k2 ∧ D.lo i 1 + k2 < D.hi i 1; omega
            · exact absurd rfl hk) (by show p = _ ∨ p = _; rw [q4]; split_ifs; exacts [Or.inr rfl, Or.inl rfl])
          have b : |X - a * w 2 * m ^ 2| ≤ ω * a * m ^ 2 := by unfold F0 at b; rw [if_pos rfl] at b; exact b
          have b := cl b
          have : f.dot w = (if f = Face.thi then (1:ℝ) else -1) * w 2 := by cases f <;> simp [Face.temporal] at hf <;> simp [Face.dot]
          simp only [this]
          rw [show (if f = Face.thi then (1:ℝ) else -1) * (X / m ^ 2) - a * ((if f = Face.thi then (1:ℝ) else -1) * w 2) = (if f = Face.thi then (1:ℝ) else -1) * (X / m ^ 2 - a * w 2) by ring, abs_mul, sgn, one_mul]; exact b
        · obtain ⟨n1, n2, n3, n4, n5⟩ := nest T' hT' hf' hj hreg
          have E := O.flt S hi hR he hf q1 q2 q3 hj n1 n2 n3
          rw [n4, n5] at E
          rw [mul_assoc, wd T' hj]
          obtain ⟨f', jj, a', b'⟩ := T'; simp only at hf'; subst hf'
          exact E.trans (by norm_num)
      · obtain ⟨d, j', rfl⟩ := face_Fc (by simpa using hf)
        set X : ℝ := (F (dE d) (fv d (fp D i d j') (D.lo i (dE (ot d)) + k1) (D.lo i 2 + k2)) : ℝ) with hX
        have sgn : |((sg j' : ℤ) : ℝ)| = 1 := by rcases f2 j' with rfl | rfl <;> simp [sg]
        refine ⟨((sg j' : ℤ) : ℝ) * (X / m ^ 2), fun _ => ⟨?_, fun T' hT' hf' hj hreg => ?_⟩⟩
        · obtain ⟨v1, v2, v3⟩ := fv_v d (fp D i d j') (D.lo i (dE (ot d)) + k1) (D.lo i 2 + k2)
          have b := hF (dE d) (fv d (fp D i d j') (D.lo i (dE (ot d)) + k1) (D.lo i 2 + k2)) (by
            have a0 := hhi (dE (ot d)); have a1 := hhi 2
            refine (all3 d _).2 ⟨fun h => absurd rfl h, fun _ => ?_, fun _ => ?_⟩
            · rw [v2]; omega
            · rw [v3]; omega) (by rw [v1]; unfold fp; split_ifs; exacts [Or.inr rfl, Or.inl rfl])
          unfold F0 at b; rw [if_neg (dF_dE d).2, sub_zero] at b
          have b := cl b
          rw [dot_l, show ((sg j' : ℤ) : ℝ) * (X / m ^ 2) - a * (((sg j' : ℤ) : ℝ) * w (dE d)) = ((sg j' : ℤ) : ℝ) * (X / m ^ 2 - a * w (dE d)) by ring, abs_mul, sgn, one_mul]; exact b
        · obtain ⟨n1, n2, n3, n4, n5⟩ := nest T' hT' hf' hj hreg
          have E := O.fl S hi hR he (inn d j') hj n1 n2 n3
          rw [n4, n5] at E
          rw [mul_assoc, wd T' hj]
          obtain ⟨f', jj, a', b'⟩ := T'; simp only at hf'; subst hf'
          exact E.trans (by norm_num)
    choose u hu using key
    exact ⟨u, fun T hT => (hu T hT).1, fun T hT => (hu T hT).2⟩
end FH.QF
#print axioms FH.QF.pure_ok
