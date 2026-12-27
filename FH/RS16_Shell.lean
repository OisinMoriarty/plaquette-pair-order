/-
The actual shell construction of G.16, conditional only on standing one-site bounds and the stated C.13 rate comparison.
-/
import FH.RS16_Window
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} 

variable {κ κ' C : ℝ}

open FHGR.U FH.T.U
variable [FHGR.U.Item3] {rk : FHG.RankRule} {Cs ps : ℝ}

theorem shell (hs : StdAt M Cs ps) (r : Rate16 rk M) : FHGR.U.X.Shell16 rk M := by
  intro Cq hq A hA hτ s₀ CK hK
  obtain ⟨t,u⟩ := std M hs A hA hτ
  obtain ⟨t',r⟩ := r A hA hτ s₀ CK hK
  refine ⟨t.sup t',1,?_⟩
  intro κ' hκ' Cy hy e he he1 Ce hc
  obtain ⟨C,hC,D₀,r⟩ := r Cy hy
  obtain ⟨D₁,p⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < κ'-A.κs by linarith)).eventually_ge_atTop 2)
  have y : Tendsto (fun x : ℝ => Cy*x^(-A.γ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hA.gpos).const_mul Cy
  obtain ⟨D₂,m⟩ := eventually_atTop.mp (y.eventually (ge_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨coeff A.X.P₀ Cq Ce C,coeff_pos _ _ hc hC,
    max (max D₀ D₁) (max D₂ (max 2 (256/e))),?_⟩
  intro q ok μ ρ Q D z₀ β d hD h₁ h₂ h₃ h₄ ht hd hb hz hi hZ hZ'
  simp only [max_le_iff] at hD
  have d2 : 2 ≤ D := hD.2.2.1
  obtain ⟨dlo,dhi,col⟩ := window he he1 d2 hD.2.2.2 h₁ h₂ h₃ h₄ hd
  have hκ : 0 < A.κs := div_pos (show 0 < A.σ from hA.x.g11.1) (by norm_num)
  obtain ⟨z0,z1⟩ := rate dhi (by linarith) hκ (p D hD.1.2) hz
  obtain ⟨hμ,hν⟩ := u q ok.left d μ ρ (by linarith) hi.2.1 hi.2.2.1
  have b1 := hb.trans (m D hD.2.1)
  have v := r q ok.right μ ρ D β d hD.1.1 dlo dhi hb hi hZ hZ'
  have a := core (Ce:=Ce) h₁ h₂ ht hd hμ hν b1 z0 z1 (by positivity) hZ (by linarith) hq
  refine a.trans ((mul_le_mul_left' v _).trans ?_)
  rw [← mul_assoc,er_exp]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (total_le (prm M A q μ ρ) A.κs (by linarith) dhi col hq hc hC))) _

#print axioms shell
end FH.RS16
