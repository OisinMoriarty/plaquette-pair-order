/-
FH.R8_D2Full. Quantitative periodic upper bound on the full unit ball
at every sufficiently large torus of a pressure-correct state.
-/
import FH.R8_D2Open
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {G : State → ℕ → Prop} {Φ : State → ℕ → MPot}
variable {A : PriorPreds} {Ψ : State → ℕ → History → ℝ}

/-- Same formula as D2per. The prefix and pressure hypotheses are required,
    and a fixed initial range of sizes is skipped, as in D.13. -/
def D2Full (A : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ (C₃ C : ℝ) (m₀ : ℕ), ∀ (S : State) (D : ℝ), SOk P₀ c S → SPrior_D A c S D → Tori G c S D →
    ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D →
      ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 →
        upper (Zper S.P (Ψ S) m w)
          (S.P.p * (m : ℝ)^3 + C₃ * V3_D.sq w * (m : ℝ)^3 + C * (m : ℝ)^(2+S.P.σ))

theorem D2Full.restrict (h : D2Full A G P₀ c Ψ) :
    KQ.D2at A G P₀ c Ψ 1 ∧ DT.D2small A G P₀ c Ψ := by
  obtain ⟨C₃, C, m₀, h⟩ := h
  refine ⟨⟨C, m₀, fun S D hs pri ht m hm0 hd hm ml => ?_⟩,
    C₃, C, m₀, fun S D hs pri ht m hm0 hd hm ml w hw =>
      h S D hs pri ht m hm0 hd hm ml w (hw.trans (rad_le_one hs.exp hm))⟩
  have h' := h S D hs pri ht m hm0 hd hm ml
  constructor
  · simpa [V3_D.sq] using h' 0 (by simp [V3_D.sq])
  · exact fun w hw => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (K.up_iff.1 (h' w hw))

set_option maxHeartbeats 1000000 in
theorem d2_full [FHGR.U.Item3] {Ok : State → ℝ → Prop} {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (pfx : KQ.Pfx P₀ c Ok Φ)
    (hsup : ∃ cp ≥ 0, ∃ D₁ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → Tori G c S D →
      D₁ ≤ D → (∃ Ψ, KQ.Sup S Ψ) ∧ FH.F4.PTie S.P cp)
    (hok : ∀ S D, SOk P₀ c S → Tori G c S D → Ok S D) :
    D2Full A G P₀ c (DT.tor Φ) := by
  obtain ⟨cp, hcp, D₁, hsup'⟩ := hsup
  obtain ⟨N, hn⟩ := exists_nat_gt D₁
  obtain ⟨Cpx, m₀, pf⟩ := pfx
  obtain ⟨Cb, -, hF⟩ := FH.F4.f8_of (P₀ := P₀)
  let O := fun S D => SOk P₀ c S ∧ SPrior_D A c S D ∧ Tori G c S D ∧ D₁ ≤ D
  obtain ⟨C, hf⟩ := hF c O cp hμ hcp
    (fun S D _ h => (hsup' S D h.1 h.2.1 h.2.2.1 h.2.2.2).1)
    (fun S D _ h => (hsup' S D h.1 h.2.1 h.2.2.1 h.2.2.2).2) Cb le_rfl

  let q := max C₁ Cb
  let e := blockC C C₂
  let U := unitC P₀ c q e
  let Cu := 56 + 4224 * P₀.τ + |Cpx| + U
  refine ⟨q + 4 * U, Cu, max m₀ N, fun S D hs pri ht m hm0 hd hm ml b hb => ?_⟩
  obtain ⟨hm1, hm2⟩ := max_le_iff.1 hm0
  obtain ⟨h1, h2, -⟩ := cube_size hd hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have md : (m : ℝ) ≤ D := by
    obtain ⟨hg, hg'⟩ := hs.d1.gap
    have d : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ml) (by linarith)
    linarith [mul_pos hg d]
  have d1 : D₁ ≤ D := hn.le.trans (le_trans (by exact_mod_cast hm2) md)
  have hsup'' := (hsup' S D hs pri ht d1).1
  obtain ⟨hPot, B, hB, hI⟩ := pf S D hs.toStateOk (hok S D hs ht) m hm1 hd ml
  have hO : O S D := ⟨hs, pri, ht, d1⟩
  have he : 0 ≤ e := by unfold e blockC; positivity
  have ho : openSup S c.str (cubeBox (m / b₀)) b ≤
      ((S.P.p * (m : ℝ) ^ 3 + (q + 4 * U) * n3 b ^ 2 * (m : ℝ) ^ 3 +
        U * (m : ℝ) ^ (2 + S.P.σ) : ℝ) : EReal) := by
    obtain ⟨Ψ, hΨ⟩ := hsup''
    have h := open_unit (q := q) hs.toStateOk hΨ h0 h1 (b := b) hb he
    rw [h2] at h
    apply h
    intro w hw hwm hwin Q hQ
    have w1 : 1 ≤ (↑(b₀ * w : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (show 0 < b₀ by norm_num [b₀]) hw
    have wl : (↑(b₀ * w : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (Nat.mul_le_mul_left b₀ hwm).trans (Nat.mul_div_le m b₀)
    have hle : Q.s = (↑(b₀ * w : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact hQ.2.1
    have hv : Q.vol = (↑(b₀ * w : ℕ) : ℝ) ^ 3 := by rw [Nat.cast_mul]; exact KQ.gc_vol hQ
    rw [← Nat.cast_mul]
    refine block_cost hs.toStateOk pri p4 w1 (wl.trans ml) hQ.1 hle hv h16 ?_ ?_
    · exact hwin.imp_left (fun h => by rw [h, Nat.mul_one])
    · apply KQ.unr_half h16
      intro lam hl
      have hbare := hf S D hs.toStateOk hO Q lam b hQ.1 (hle.symm ▸ w1)
        (hle.trans_le (wl.trans md)) hl hb
      rwa [hv, hle] at hbare
  have hu := torus_upper hd hm hs.toStateOk h0 hsup'' hPot hB hI (b := b) hb ho
  apply K.up_iff.2
  refine hu.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have heq : n3 b ^ 2 = V3_D.sq b := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [heq]
  unfold Cu
  linarith only [carry_cost Cpx m1 hs.exp.σpos P₀.hτ]

end FH.R8
#print axioms FH.R8.d2_full
#print axioms FH.R8.D2Full.restrict
