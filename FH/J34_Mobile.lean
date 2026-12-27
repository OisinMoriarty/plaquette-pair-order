/- A temporal tile sees the actual word, restricted to the core.
   Restriction does not change a witness of mobility on that tile. -/
import FH.J33_Axis
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J34
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)


lemma restrict (h : J22.Contact W B T) (w : Word)
    (u : Mobile (T.sites B) w) :
    Mobile (T.sites B) (rst W.sites w) := by
  rcases u with ⟨x,hx,b⟩|⟨x,hx,y,hy,i,j,l⟩
  · refine Or.inl ⟨x,hx,?_⟩
    simpa [rst,J22.sub_sites h hx] using b
  · refine Or.inr ⟨x,hx,y,hy,i,?_⟩
    simpa [rst,J22.sub_sites h hx,J22.sub_sites h hy] using And.intro j l

lemma mobile (h : J22.Contact W B T) (u : T.f.temporal = true)
    (eq : E = (J22.rect B T).rel V)
    (m : Mobile (E.sites V) (wordAt lam.wlo (J10.parent lam ℓ) (V.t0+E.t))) :
    Mobile (T.sites B) (if T.f = .tlo then (J10.read W lam ℓ).wlo
      else (J10.read W lam ℓ).whi) := by
  rw [eq, J22.patch_sites h u,J22.rebase_t] at m
  have e := h.edge
  cases f : T.f <;> simp [f,Face.temporal] at u
  all_goals
    simp only [f,J22.On] at e
    simp only [J22.rect,f,e] at m
    simpa [J10.read,J10.Top,HX.Cu.J9.first] using restrict h _ m

end FH.J34
#print axioms FH.J34.mobile
