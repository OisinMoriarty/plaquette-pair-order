/-
  Uniform bare leaves, including the pin activity and the slope term, for every sequence supplied by the model.
-/
import FH.SH_PExternal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
variable {X : Fixd} {Cb C₀ : ℝ} {b : Fin 3 → ℝ}

def Bare (rk : RankRule) (c : Case) (Cb C₀ : ℝ) :=
  ∀ G : Graph, ∀ b : Fin 3 → ℝ, n3 b ≤ 1 → ∀ Q : Box, 1 ≤ Q.len →
    ∀ lam E, Unrestr Q lam → (∀ e, Full Q G e → displacement G b e ≤ (G.edge e).charge) →
    mass Q (cash rk c E Q lam G [] (fixed c.P G b)) ≤
      er (Real.exp (FH.F4.bE c.P Cb C₀ c.g b Q))

theorem bare_uniform (rk : RankRule) (X : Fixd) (hx : 0 ≤ X.Cst)
    (ht : FH.N8.PureBound X.P₀.τ X.pst) :
    ∃ Cb > 0, ∃ C₀ > 0, ∀ c, FH.U.SPrior rk X c → Bare rk c Cb C₀ := by
  obtain ⟨Cb,hb,aux⟩ := FH.F4.F8_K X.P₀.hτ
  obtain ⟨C0,h0,aux⟩ := aux X.Cst X.Cst hx hx
  refine ⟨Cb,hb,C0+3,by linarith,fun c hc G b hb Q hQ lam E hw hr => ?_⟩
  obtain ⟨hτ,hε,hμ,hν,he⟩ := FH.N8.pok_of_std ht hc
  have h : ∀ l, PhiOnM c.Φ Q E G.marks l ≤ c.P.ε₀ * (3 * Q.vol) :=
    fun l => (le_abs_self _).trans (FH.U.phi_boundF hc.c11 hε hQ E G.marks l)
  have l := (aux _ ⟨hτ,hε,hμ,hν,he⟩ _ (g_nonneg c) b Q hb _ _ _ (prescribed hw G) h).1
    lam.wlo lam.whi
  refine (empty_le rk c E Q (show plain lam from fun a ha => (hw a ha).1) G b hr).trans
    (l.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  have h₁ := mul_nonneg (g_nonneg c) (volume_nn Q)
  have h₂ : 0 ≤ ((Q.L1:ℝ)+Q.L2)*Q.len := by have := Q.hlen; positivity
  unfold FH.F4.bE
  linarith

theorem small_flags (hf : FlagsOk c.P c.r₀ s Q Fl) (hk : 1 ≤ c.P.K) (hs : 0 ≤ s)
    (hr : s < c.r₀) : Fl = [] := by
  by_contra hn
  obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil Fl hn
  have h := hf.scale F hF
  have hk' : (1:ℝ) ≤ c.P.K := by exact_mod_cast hk
  exact hr.not_ge (h.1.trans (h.2.trans (div_le_self hs hk')))

theorem bare_limit (hc : FH.U.SPrior rk X c) : 3/2 * c.Df < c.r₀ := by
  obtain ⟨hd,hΛ,hr,_⟩ := hc.par
  have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 4 by decide)
  have h1 : c.Df ≤ c.Λ := hdf.trans hΛ
  have h2 : c.Λ ≤ c.Λ^2 := by nlinarith
  exact lt_of_lt_of_le (by linarith : 3/2*c.Df < 2*c.Λ^2 + 1)
    ((Real.add_one_le_exp _).trans hr)

#print axioms bare_uniform
#print axioms small_flags
#print axioms bare_limit
end FH.QG.SH.MF
