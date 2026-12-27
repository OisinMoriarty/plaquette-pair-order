/-
A shifted temporal tile that is large enough contains a full elementary rectangle of the outer grid. Its mobile witness transfers site by site.
-/
import FH.C8_Rectangles
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}
variable {y₁ : ℝ}


theorem carry {X Y : Finset Site} {w z : Word} (h : X ⊆ Y) (he : ∀ x ∈ X, w x = z x)
    (m : Mobile X w) : Mobile Y z := by
  rcases m with ⟨x,hx,r⟩|⟨x,hx,y,hy,e,r,s⟩
  · exact Or.inl ⟨x,h hx,by rw [← he x hx];exact r⟩
  · exact Or.inr ⟨x,h hx,y,h hy,e,by rw [← he x hx];exact r,by rw [← he x hx,← he y hy];exact s⟩

theorem CopyR.mob (h : CopyR Q lam W w T.f) (ht : T ∈ tilesAt T.j)
    (hf : T.f.temporal = true) (nq : NQ Q κ J R) (hj : J = lastLevel P.B Q.s)
    (hr : Regular Pal P Q lam l) (hv : ∀ f, |l f| ≤ 1/100) (hn : |P.ν-1| ≤ 1/400)
    (rate : Rate P κ R (l T.f) Cm A)
    (hc : Clip Q W T J) (hs : Shape W κ T) (hw : Cm ≤ T.width W) :
    Mobile (T.sites W) (QF.wf T.f w) := by
  obtain ⟨⟨a,b⟩,⟨h₁,h₂⟩,_⟩ := dir nq T.f
  have h8 := rate.b8
  have bound {x : ℝ} (hx : |x-R| ≤ 257) : x ≤ 3 * P.B := by
    linarith [rate.high,(abs_le.mp hx).2]
  have lo : 0 ≤ 3 * (P.B:ℝ) := by positivity
  obtain ⟨i,hi,x1,x2⟩ := QF.whole a (fun i hi => bound (h₁ i hi)) hc.w hc.e
    (by change 2 * _ < dx W T; linarith [rate.whole,(abs_le.mp hs.x).1]) lo
  obtain ⟨j,hj',y1,y2⟩ := QF.whole b (fun i hi => bound (h₂ i hi)) hc.s hc.n
    (by change 2 * _ < dy W T; linarith [rate.whole,(abs_le.mp hs.y).1]) lo
  have sub : (⟨T.f,J,i,j⟩ : Tile).sites Q ⊆ T.sites W := by
    rw [site_rc,sites_cut h.lat ht hf h.sub]
    intro x hx
    obtain ⟨hx,⟨z1,z2⟩,z3,z4⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,⟨x1.trans z1,z2.trans_le x2⟩,y1.trans z3,z4.trans_le y2⟩
  exact carry sub (fun x hx => (h.time hf _ (mem_filter.mp (sub hx)).1).symm)
    (mobQ nq hj hr hn hv hf hi hj')

end FH.C8
#print axioms FH.C8.CopyR.mob
