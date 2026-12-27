import FH.B86S_Initial
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.R6 FH.R5
noncomputable section
namespace FH.B86S

variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst}

theorem raise_ok {κ δ : ℝ} {L : Label M g} (h : Ok5 mG agree κ δ L)
    {A : ℝ} (ha : L.A ≤ A) : Ok5 mG agree κ δ {L with A := A} := by
  refine ⟨h.conn, h.m1, h.prob, h.inside, h.res, h.dis, h.A0.trans ha, h.tri, ?_, h.mm⟩
  obtain ⟨d,hd,hm,hh⟩ := h.gd
  refine ⟨d, hd, hm, fun θ hθ s hs => ?_⟩
  obtain ⟨a,b,c',d'⟩ := hh θ hθ s hs
  exact ⟨a, fun ω G y hy => (b ω G y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
      (FH.R6.ind01 L ω G s).1), c', d'⟩

theorem in_envelope {F : Fam M g} {l Cr a t : ℝ}
    (h : FH.R6.In5 mG agree c l Cr F)
    (ha : ∀ i, (F.lab i).A ≤ ((envelope F a).lab i).A)
    (hb : BLe c (envelope F a) t 1) :
    FH.R6.In5 mG agree c t Cr (envelope F a) :=
  ⟨fun i => raise_ok (h.ok i) (ha i), h.flag, h.size, hb⟩

theorem spn_same (F : Fam M g) (a : ℝ) :
    Spn (envelope F a) = Spn F := rfl

theorem initial_input {D : Local} (hD : D.Good) (b : SBas D) (hc : c.Ok)
    (B m₀ : ℝ) (hm : 0 ≤ m₀) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
      ∀ ε, 0 < ε → ε ≤ Real.exp (-R₀) → ∀ P : Params, |P.τ * P.μ| ≤ m₀ →
      ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d → ∀ r : ℝ,
      let F := famC (F0B b ε P hor d J c.κ r)
      ∀ a : ℝ, c.lam R₀ 0 + B + Real.log 38 ≤ a → a ≤ R₀ / 12 →
      FH.R6.In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam R₀ 0 + B) 14 (envelope F a) ∧
      ∀ i, FH.R6.CN.LokS (Spn F) ((envelope F a).lab i) := by
  obtain ⟨R₁, h1, h⟩ := initial b hD c hc B m₀ hm
  refine ⟨R₁, h1, fun R₀ hR ε e0 e P hP hor d J _ _ ed d4 r a la ua => ?_⟩
  obtain ⟨hz, -, hb⟩ := h R₀ hR ε e0 e P hP hor d J ed d4 r
  have hi := in5C hD b e0 P hor ed d4 c (by linarith [hc.k, le_max_right c.Ccl 0]) hc.s.2.2 r _ hb
  have he := in_envelope hi (a := a) (fun i => (hz i).trans (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ua (Nat.cast_nonneg _)))))
    (count b c ε P hor d J r a _ la)
  exact ⟨he, FH.CN.spn_lokS _ he.flag⟩
end FH.B86S
#print axioms FH.B86S.raise_ok
#print axioms FH.B86S.in_envelope
#print axioms FH.B86S.spn_same
#print axioms FH.B86S.initial_input
