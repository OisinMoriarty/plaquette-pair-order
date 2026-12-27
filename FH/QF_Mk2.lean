/-
FH.QF_Mk2: volumes and boundary cells of the cubes; cubes of inner cells have their own dyadic grid; their corners and times are in the residue class and phase; dependence of all time planes on the phase (Lemma D.13.5). No axioms, no `sorry`.
-/
import FH.QF_Mk
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- the volumes add up -/
theorem vol_fam {ι : Type} {I : Finset ι} {G : Gd} {Q : Box} {ℓ : ℝ} {lo hi : ι → N3} (hG : G.Ok Q ℓ) (hF : Fam I G.M lo hi) (ph : Phase) (sd : ι → ℝ) : ∑ i ∈ I, (G.bx ph (sd i) (lo i) (hi i)).vol = Q.vol := by
  classical
  let g : N3 → ℝ := fun c => ∏ k, (G.P k ((c k + 1) * G.R) - G.P k (c k * G.R))
  have one : Q.vol = ∑ c ∈ cel G.M, g c := by
    have h := bx_vol (ph := ph) (s := 1) (lo := fun _ => 0) (hi := fun _ => G.M) hG fun k => ⟨hG.M0, le_rfl⟩
    have e : (G.bx ph 1 (fun _ => 0) fun _ => G.M).vol = Q.vol := by
      obtain ⟨a, b, c, d⟩ := bx_x (ph := ph) (s := 1) (lo := fun _ => 0) (hi := fun _ => G.M) hG fun k => ⟨hG.M0, le_rfl⟩
      have x : (G.bx ph 1 (fun _ => 0) fun _ => G.M).x1 = Q.x1 := by show G.X 0 (0 * G.R) = _; rw [zero_mul]; exact hG.x0
      have y : (G.bx ph 1 (fun _ => 0) fun _ => G.M).x2 = Q.x2 := by show G.X 1 (0 * G.R) = _; rw [zero_mul]; exact hG.y0
      have x' : G.X 0 (G.M * G.R) = Q.x1 + Q.L1 := hG.x1
      have y' : G.X 1 (G.M * G.R) = Q.x2 + Q.L2 := hG.y1
      have t' : G.T (G.M * G.R) = Q.t1 := hG.t1
      rw [x, x'] at a; rw [y, y'] at b; rw [t', zero_mul, hG.t0] at c
      have a' : (G.bx ph 1 (fun _ => 0) fun _ => G.M).L1 = Q.L1 := by omega
      have b' : (G.bx ph 1 (fun _ => 0) fun _ => G.M).L2 = Q.L2 := by omega
      unfold Box.vol; rw [a', b', c]; unfold Box.t1; ring
    rw [← e, h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp [mem_cel, Fintype.mem_piFinset]
  rw [one, Finset.sum_congr rfl fun i hi' => bx_vol hG (hF.lt i hi')]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp only [Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi', h⟩; exact mem_cel.2 fun k => (h k).2.trans_le (hF.lt i hi' k).2
    · intro h; obtain ⟨i, h, -⟩ := hF.un c h; exact ⟨i, h⟩
  · intro i hi' j hj hne
    refine Finset.disjoint_left.2 fun c h1 h2 => hne ?_
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at h1 h2
    exact (hF.un c (mem_cel.2 fun k => (h1 k).2.trans_le (hF.lt i hi' k).2)).unique ⟨hi', h1⟩ ⟨hj, h2⟩
theorem card_fam {ι : Type} {I : Finset ι} {M : ℕ} {lo hi : ι → N3} (hF : Fam I M lo hi) : I.card ≤ M ^ 3 := by
  classical
  have : I.card ≤ (cel M).card := Finset.card_le_card_of_injOn lo (fun i hi' => mem_cel.2 fun k => by have := hF.lt i hi' k; omega) fun i hi' j hj e => by
    refine (hF.un (lo i) (mem_cel.2 fun k => by have := hF.lt i hi' k; omega)).unique ⟨hi', fun k => ⟨le_rfl, (hF.lt i hi' k).1⟩⟩ ⟨hj, fun k => ?_⟩
    rw [show lo i = lo j from e]; exact ⟨le_rfl, (hF.lt j hj k).1⟩
  refine this.trans (le_of_eq ?_)
  have e : cel M = Fintype.piFinset fun _ : Fin 3 => Finset.range M := by ext c; simp [mem_cel, Fintype.mem_piFinset]
  rw [e, Fintype.card_piFinset]; simp
theorem bdC_le {V : Box} {S : ℝ} (h0 : 1 ≤ V.len) (h1 : (V.L1 : ℝ) ≤ S) (h2 : (V.L2 : ℝ) ≤ S) (h3 : V.len ≤ S) : ((bdC V).card : ℝ) ≤ 18 * S ^ 2 := by
  refine (bdC_card h0).trans ?_
  have a : (0:ℝ) ≤ V.L1 := Nat.cast_nonneg _
  have b : (0:ℝ) ≤ V.L2 := Nat.cast_nonneg _
  have p1 : (V.L1 : ℝ) * V.L2 ≤ S * S := by gcongr; linarith
  have p2 : (V.L1 : ℝ) * V.len ≤ S * S := by gcongr <;> linarith
  have p3 : (V.L2 : ℝ) * V.len ≤ S * S := by gcongr <;> linarith
  unfold FH.B.bArea; nlinarith
section
variable {Q : Box} {k cP θ : ℝ} {qP m Jm n B : ℕ} {I : Finset Dq} (h : Hm Q k cP qP m Jm n) (hθ : θ ∈ Set.Ico 0 cP) (hI : Fc3 I Jm) {q : Dq} (hq : q ∈ I)
include h hθ hI hq
/-- **the grid of an inner cube** -/
theorem own_q {D : Cx Dq} (DG : D.G = Gθ Q cP qP m Jm n θ) (Dl : D.lo = qlo Jm) (Dh : D.hi = qhi Jm) (hin : ∀ k, qlo Jm q k ≠ 0 ∧ qhi Jm q k ≠ 2 ^ Jm) : Own D ⟨Q.ph.o, false, false, false⟩ (qs Jm m) q ((Jm - q.1) + n) := by
  have S := h.sh hθ
  have l := hI.fam.lt q hq
  have sd := sides h hθ hI hq
  have V : D.V ⟨Q.ph.o, false, false, false⟩ (qs Jm m) q = Vq Q cP qP m Jm n θ q := by unfold Cx.V Vq; rw [DG, Dl, Dh]
  have hh : ∀ k, qhi Jm q k = qlo Jm q k + 2 ^ (Jm - q.1) := fun k => by unfold qhi qlo; ring
  have R : D.G.R = 2 ^ n := by rw [DG]; rfl
  obtain ⟨sO, -, -, -, sE⟩ := sd
  have sE := sE hin
  refine own_of (by rw [V]; exact sO) (fun k => ?_) fun f k' hk' => ?_
  · unfold FH.QF.nn; rw [Dl, Dh, hh, Nat.add_sub_cancel_left, R, pow_add]
  have px : ∀ d : Fin 2, ∀ x, D.G.X d x = (GG Q Q.ph.o (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) n).X d x := fun d x => by rw [DG]; rfl
  have L1e : (Vq Q cP qP m Jm n θ q).L1 = 2 ^ (Jm - q.1) * m := by have := sE.1; unfold qs at this; exact_mod_cast this
  have L2e : (Vq Q cP qP m Jm n θ q).L2 = 2 ^ (Jm - q.1) * m := by have := sE.2.1; unfold qs at this; exact_mod_cast this
  have x1 : (Vq Q cP qP m Jm n θ q).x1 = pm Q.x1 (Q.x1 + Q.L1) (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 0) := by
    show (Gθ Q cP qP m Jm n θ).X 0 (_ * (Gθ Q cP qP m Jm n θ).R) = _; unfold Gθ; rw [GG_x, if_pos rfl]
  have x2 : (Vq Q cP qP m Jm n θ q).x2 = pm Q.x2 (Q.x2 + Q.L2) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 1) := by
    show (Gθ Q cP qP m Jm n θ).X 1 (_ * (Gθ Q cP qP m Jm n θ).R) = _; unfold Gθ; rw [GG_x, if_neg (by decide)]
  have t0 : (Vq Q cP qP m Jm n θ q).t0 = pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 2) := by
    show (Gθ Q cP qP m Jm n θ).T (_ * (Gθ Q cP qP m Jm n θ).R) = _; unfold Gθ; rw [GG_t]
  have hu : ∀ k, qlo Jm q k + 2 ^ (Jm - q.1) < 2 ^ Jm := fun k => by rw [← hh]; have := (l k).2; have := (hin k).2; omega
  have h1 : ∀ k, 1 ≤ qlo Jm q k := fun k => by have := (hin k).1; omega
  have A0 : (xplane Q.ph.o.1 false (Vq Q cP qP m Jm n θ q).x1 ((Vq Q cP qP m Jm n θ q).x1 + (Vq Q cP qP m Jm n θ q).L1) ((Jm - q.1) + n) k' : ℝ) = Ap D q 0 k' := by
    unfold Ap; rw [Dl, R]; show _ = ((D.G.X 0 (qlo Jm q 0 * 2 ^ n + k') : ℤ) : ℝ)
    rw [px, L1e, x1, ← own_x (n := n) S.c1 S.bm (h1 0) (hu 0) hk']; rfl
  have A1 : (xplane Q.ph.o.2 false (Vq Q cP qP m Jm n θ q).x2 ((Vq Q cP qP m Jm n θ q).x2 + (Vq Q cP qP m Jm n θ q).L2) ((Jm - q.1) + n) k' : ℝ) = Ap D q 1 k' := by
    unfold Ap; rw [Dl, R]; show _ = ((D.G.X 1 (qlo Jm q 1 * 2 ^ n + k') : ℤ) : ℝ)
    rw [px, L2e, x2, ← own_x (n := n) S.c2 S.bm (h1 1) (hu 1) hk']; rfl
  have A2 : tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) k' = Ap D q 2 k' := by
    unfold Ap tplane; rw [Dl, R, sE.2.2, t0]; unfold qs; rw [← own_t (n := n) (h1 2) (hu 2) hk', DG]; rfl
  rw [V]
  cases f <;> simp only [pl1, pl2, ax1, ax2] <;> first | exact ⟨A1, A2⟩ | exact ⟨A0, A2⟩ | exact ⟨A0, A1⟩
/-- residues and phase of an inner cube -/
theorem res_q (hin : ∀ k, qlo Jm q k ≠ 0 ∧ qhi Jm q k ≠ 2 ^ Jm) : ((b₀ * qP : ℕ) : ℤ) ∣ (Vq Q cP qP m Jm n θ q).x1 - Q.ph.o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (Vq Q cP qP m Jm n θ q).x2 - Q.ph.o.2 ∧ ∃ i : ℤ, (Vq Q cP qP m Jm n θ q).t0 = θ + i * cP := by
  have l := hI.fam.lt q hq
  have hu : ∀ k, qlo Jm q k < 2 ^ Jm := fun k => (l k).1.trans_le (l k).2
  have dm : ((b₀ * qP : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 h.mq
  have gen : ∀ (o : ℤ) (A B a' : ℤ) (i : ℕ), i ≠ 0 → i < 2 ^ Jm → ((b₀ * qP : ℕ) : ℤ) ∣ a' - o → ((b₀ * qP : ℕ) : ℤ) ∣ pm A B a' m (2 ^ Jm) i - o := fun o A B a' i h1 h2 h3 => by
    unfold pm; rw [if_neg h1, if_pos h2, show a' + ((i - 1 : ℕ) : ℤ) * m - o = (a' - o) + ((i - 1 : ℕ) : ℤ) * m by ring]
    exact dvd_add h3 (Dvd.dvd.mul_left dm _)
  have aa : ∀ (o : ℤ) (lo L : ℝ), ((b₀ * qP : ℕ) : ℤ) ∣ aX o (b₀ * qP) lo L m (2 ^ Jm) - o := fun o lo L => by unfold aX; rw [add_sub_cancel_left]; exact Dvd.intro _ rfl
  refine ⟨?_, ?_, ?_⟩
  · show _ ∣ (Gθ Q cP qP m Jm n θ).X 0 (_ * (Gθ Q cP qP m Jm n θ).R) - _
    unfold Gθ; rw [GG_x, if_pos rfl]; exact gen _ _ _ _ _ (hin 0).1 (hu 0) (aa _ _ _)
  · show _ ∣ (Gθ Q cP qP m Jm n θ).X 1 (_ * (Gθ Q cP qP m Jm n θ).R) - _
    unfold Gθ; rw [GG_x, if_neg (by decide)]; exact gen _ _ _ _ _ (hin 1).1 (hu 1) (aa _ _ _)
  · show ∃ i : ℤ, (Gθ Q cP qP m Jm n θ).T (_ * (Gθ Q cP qP m Jm n θ).R) = _
    unfold Gθ; rw [GG_t]; unfold pm; rw [if_neg (hin 2).1, if_pos (hu 2)]
    obtain ⟨z, hz⟩ := h.mq
    refine ⟨⌊(Q.t0 + (Q.len - ((2 ^ Jm - 2 : ℕ) : ℝ) * m) / 2) / cP⌋ + ((qlo Jm q 2 - 1 : ℕ) : ℤ) * z, ?_⟩
    have : (m : ℝ) = cP * z := by rw [h.cPq, hz]; push_cast; ring
    unfold aT; push_cast; rw [this]; ring
end
/-! ### time planes as functions of the phase -/
/-- mesh time plane `x` at phase `θ`: `α + σ θ`, with `σ = 1` inside -/
def tA (Q : Box) (cP : ℝ) (m Jm x : ℕ) : ℝ := if x = 0 then Q.t0 else if x < 2 ^ Jm then aT 0 cP Q.t0 Q.len m (2 ^ Jm) + ((x - 1 : ℕ) : ℝ) * m else Q.t1
def tB (Jm x : ℕ) : ℝ := if x = 0 then 0 else if x < 2 ^ Jm then 1 else 0
theorem tAB (Q : Box) (cP θ : ℝ) (m Jm x : ℕ) : pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x = tA Q cP m Jm x + tB Jm x * θ := by
  unfold pm tA tB aT; split_ifs <;> ring
/-- plane `y/2^N` between the mesh planes `x1, x2` -/
theorem plAB (Q : Box) (cP θ : ℝ) (m Jm x1 x2 y N : ℕ) : pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x1 + (pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x2 - pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) x1) * y / 2 ^ N =
    (tA Q cP m Jm x1 + (tA Q cP m Jm x2 - tA Q cP m Jm x1) * y / 2 ^ N) + (tB Jm x1 + (tB Jm x2 - tB Jm x1) * y / 2 ^ N) * θ := by
  rw [tAB, tAB]; ring
/-- the speed is at least `2^{-N}` unless the plane is in a time face of `Q` -/
theorem spd {Jm x1 x2 y N : ℕ} (h : x1 < x2) (h2 : x2 ≤ 2 ^ Jm) (h3 : ¬ (x1 = 0 ∧ x2 = 2 ^ Jm)) (hy : y ≤ 2 ^ N) (h4 : ¬ (x1 = 0 ∧ y = 0)) (h5 : ¬ (x2 = 2 ^ Jm ∧ y = 2 ^ N)) : (1:ℝ) / 2 ^ N ≤ |tB Jm x1 + (tB Jm x2 - tB Jm x1) * y / 2 ^ N| := by
  have hp : (0:ℝ) < 2 ^ N := by positivity
  have p1 : (1:ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  by_cases a : x1 = 0
  · have b : x2 ≠ 2 ^ Jm := fun h => h3 ⟨a, h⟩
    have y1 : 1 ≤ y := by by_contra hc; exact h4 ⟨a, by omega⟩
    have e : tB Jm x1 = 0 := if_pos a
    have e2 : tB Jm x2 = 1 := by unfold tB; rw [if_neg (by omega), if_pos (by omega)]
    rw [e, e2, sub_zero, one_mul, zero_add]
    refine le_trans ?_ (le_abs_self _)
    have : (1:ℝ) ≤ y := by exact_mod_cast y1
    gcongr
  · have e : tB Jm x1 = 1 := by unfold tB; rw [if_neg a, if_pos (by omega)]
    by_cases b : x2 = 2 ^ Jm
    · have e2 : tB Jm x2 = 0 := by unfold tB; rw [if_neg (by omega), if_neg (by omega)]
      have y1 : y + 1 ≤ 2 ^ N := by by_contra hc; exact h5 ⟨b, by omega⟩
      have y2 : (y : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast y1
      rw [e, e2]; refine le_trans ?_ (le_abs_self _)
      rw [div_le_iff₀ hp]; have : (1 + (0 - 1) * (y:ℝ) / 2 ^ N) * 2 ^ N = 2 ^ N - y := by field_simp; ring
      rw [this]; linarith
    · have e2 : tB Jm x2 = 1 := by unfold tB; rw [if_neg (by omega), if_pos (by omega)]
      rw [e, e2, sub_self, zero_mul, zero_div, add_zero, abs_one, div_le_one hp]; exact p1
end FH.QF
#print axioms FH.QF.vol_fam
#print axioms FH.QF.own_q
#print axioms FH.QF.res_q
#print axioms FH.QF.spd
