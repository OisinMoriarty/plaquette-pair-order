/-
V84S_Close. `Q84.Field` on group B of H.13 (modules C86*)'s path with the integrability and
measurability clauses of `Match` discharged. What remains is `Request`
(group A of H.13 (modules W13_*, W13L_*)) and `Kernels`, both INPUT.
-/
import FH.V84S_Int

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need

variable {D : Local} {b : SBas D} {ε μ : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {E : Type} [Fintype E]
  {c : Cst} {R₀ : ℝ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {N : ℕ} {η : ℝ}
  (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- INPUT. The three representation clauses of `Match`. They need the local
form of H.8, H.9 (sup over density times inside the sum over event bins) and
the one-sided limits of B at the events for the bare part. -/
structure Kernels (hs : Link d × Fin J → ℝ) (ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1)
    {α ι : Type} [Countable α] (B : J86.Book d J α) (U : J86.E.Shifts J)
    (ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (l a : Link d → E) (cs : J86D.Join.Costs) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop where
  adm : ∀ z : Link d × Fin J, ∀ᵐ γ ∂law b ε P hor d J c R₀ N,
    J86.E.Packet (J86.E.Sample B f cs.density U z.2 z.2 z.1 z.1) 1 (vvB b ε P hor c R₀ ρ τ N (f z.1) z.2 (hs z) (ht z) γ)
  third : ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop,
    ∃ (Y : J86S.Third (FH.C86Q.path b ε P hor d J c R₀ N q h₂) α) (R : J86S.Rates (FH.C86Q.path b ε P hor d J c R₀ N q h₂) α),
      Y.Valid (.series inferInstance) B B f cs.density cs.current U ∧ R.Valid B f o cs.linked ∧
      ev.A f o + R.one B (.series inferInstance) + R.two B (.series inferInstance) f +
        Y.mean (.series inferInstance) + R.four B (.series inferInstance) f ≤
        (disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re + γ
  fourth : ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop, ∃ X : Fin 11 → ℝ,
    J86D.Join.Parts (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs X ∧
      ∑ n, T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n ≤ ∑ n, X n + γ

/-- **`Q84.Field` from `Request`, `Probes`, `Tame` and `Kernels`.** -/
theorem field_close (hD : D.Good) (hτ₀ : 0 ≤ P.τ)
    (h : Request b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η)
    {T' : Type} [Fintype T'] {r : Readout J T'} {B₀ : ℝ} (hp : Interface.Probes b ε hor d J r ρ τ B₀)
    (hT : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Tame b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ ∧
      ∀ m : ℕ, Tame b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    {z : E → ℂ} (hρ : ∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e)
    (hτ : ∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e)
    {l a : Link d → E} (hl : ∀ e, Op (l e) = FH.HR.D84G.rate D e) (ha : ∀ e, Op (a e) = Je D.bF e)
    (hz : ∀ e, z (a e) = -1)
    {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {K : ℝ} (hK : 1 ≤ K) (hf : ∀ e x, |f e x| ≤ K) (ho : ∀ e, |o e| ≤ K)
    {hs : Link d × Fin J → ℝ} {ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1} {α ι : Type} [Countable α]
    {B : J86.Book d J α} {U : J86.E.Shifts J} {ev : J86S.Events (FH.C86Q.path b ε P hor d J c R₀ N q h₂) ι}
    {cs : J86D.Join.Costs} (hM : Kernels (J := J) (P := P) (c := c) (R₀ := R₀) (N := N) q h₂ hs ht B U ev f o l a cs ρ τ)
    (r₀ : ℝ) (e1 : 2 * dErr d K η ≤ cs.sample)
    (e3 : 2 * Nn d * (K^2 * η) < Nn d * (D.τ*J)) (e4 : (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J)) :
    FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N q h₂) B U ev f o cs
      (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) :=
  field_of q h₂ hD h (fun k s x h0 h1 => (B_meas hD h₂ (fun u hu => (hT u hu).1) k s x h0 h1).aestronglyMeasurable)
    hρ hτ hl ha hz hK hf ho
    ⟨hM.adm, hM.third, I4_int hp.ord hp.ordm (zero_le_one.trans hp.one) (fun m u hu => (hT u hu).2 m) hτ₀ h.meas
      (Request.Zpos h) f o a, hM.fourth⟩ r₀ e1 e3 e4
end FH.V84S
#print axioms FH.V84S.field_close
