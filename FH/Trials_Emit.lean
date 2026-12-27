/-
Both orientations of a nearest-neighbour crossing, including the direction
of the face, its unwrapped foot, and the two letters of the retained site.
-/
import FH.Trials_Which
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}
variable {A : ℝ × Ac d} {u : Pl d × Letter × Letter} {x₀ y₀ : Site}

variable {L : List (Pl d × Letter × Letter)} {t : ℝ}

theorem move_half (z : Site) (j : ℤ) (t : ℝ) (p : Site) (α β : Letter) (f : Face) :
    move z j (half t p α β f) = half (t+j) (p+z) α β f := by
  cases f <;> simp [move,half,tag,faceFoot]

omit [NeZero J] in
theorem emit_eq (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (hx : x₀ ∈ Q.sites) (hy : y₀ ∉ Q.sites) (hv : y₀ ∈ V.1.sites)
    (hl : Pair L x₀ y₀) (t : ℝ) (u : Pl d × Letter × Letter) :
    emit (shift z j Q) L (t+j) u (x₀+z) =
      let mk := half t x₀ u.2.1 u.2.2
      if (x₀.1-1,x₀.2) = y₀ then [move z j (mk .x1lo)] else
      if (x₀.1+1,x₀.2) = y₀ then [move z j (mk .x1hi)] else
      if (x₀.1,x₀.2-1) = y₀ then [move z j (mk .x2lo)] else
      if (x₀.1,x₀.2+1) = y₀ then [move z j (mk .x2hi)] else [] := by
  have f := @far_iff d J _ V Q z j x₀ y₀ L hn hp hx hy hv hl
  have a := f (p:=(x₀.1-1,x₀.2)) (by simp) (by simp)
  have b := f (p:=(x₀.1+1,x₀.2)) (by simp) (by simp)
  have c := f (p:=(x₀.1,x₀.2-1)) (by simp) (by simp)
  have d := f (p:=(x₀.1,x₀.2+1)) (by simp) (by simp)
  unfold emit
  rw [show ((x₀+z).1-1,(x₀+z).2) = (x₀.1-1,x₀.2)+z by ext <;> simp; ring,
      show ((x₀+z).1+1,(x₀+z).2) = (x₀.1+1,x₀.2)+z by ext <;> simp; ring,
      show ((x₀+z).1,(x₀+z).2-1) = (x₀.1,x₀.2-1)+z by ext <;> simp; ring,
      show ((x₀+z).1,(x₀+z).2+1) = (x₀.1,x₀.2+1)+z by ext <;> simp; ring]
  simp only [a,b,c,d,move_half]

omit [NeZero J] in
theorem out_emit (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (hx : x₀ ∈ Q.sites) (hy : nbr x₀ hor ∉ Q.sites) (hv : nbr x₀ hor ∈ V.1.sites)
    (hl : Pair L x₀ (nbr x₀ hor)) (t : ℝ) (u : Pl d × Letter × Letter) :
    emit (shift z j Q) L (t+j) u (x₀+z) = [move z j (half t x₀ u.2.1 u.2.2
      (if hor then .x1hi else .x2hi))] := by
  rw [emit_eq hn hp hx hy hv hl]
  cases hor <;> simp [nbr,Prod.ext_iff,show ∀ x : ℤ, x-1 ≠ x+1 by omega]

omit [NeZero J] in
theorem in_emit (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (hx : nbr x₀ hor ∈ Q.sites) (hy : x₀ ∉ Q.sites) (hv : x₀ ∈ V.1.sites)
    (hl : Pair L (nbr x₀ hor) x₀) (t : ℝ) (u : Pl d × Letter × Letter) :
    emit (shift z j Q) L (t+j) u (nbr x₀ hor+z) = [move z j (half t (nbr x₀ hor) u.2.1 u.2.2
      (if hor then .x1lo else .x2lo))] := by
  rw [emit_eq hn hp hx hy hv hl]
  cases hor <;> simp [nbr,Prod.ext_iff]
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.in_emit
#print axioms FH.RiskH.Tests.out_emit

