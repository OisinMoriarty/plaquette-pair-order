/- The net balance on an arbitrary interior rectangular prism.
   No lattice or near-cube assumption enters this identity. -/
import FH.J22_Spatial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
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


lemma run_inner (c : Clean B lam) (h : Allowed Q B lam ℓ) :
    last B lam ℓ (cross B ℓ) (first B lam ℓ) = some (Top B lam ℓ) := by
  obtain ⟨hs,_,hn,v,hr⟩ := h
  refine (run_ch _ _ _).mpr fun x => ?_
  by_cases hx : x ∈ B.sites
  · have ho : So' Timed.t (parent lam ℓ) := chron_so _
    have t := word_ch ho hr B.t1 x
    rw [J10.split c hn hx,ch_append,word_ch ho hr B.t0 x,Option.bind_some] at t
    rw [aligned _ _ _ hs hx]
    simpa only [first,J10.Top,rst,if_pos hx,parent] using t
  · unfold inside
    rw [al_out (Ml := ℓ) hx _ _ (List.Perm.refl _)]
    simp [first,J10.Top,rst,hx,ch,R4.chain]

lemma balanced (c : Clean B lam) (h : Allowed Q B lam ℓ) :
    netCount B (J10.read B lam ℓ) = 0 := by
  have hw := run_inner c h
  have e := read_eq c h rfl hw
  have u := J15.wf h.2.1 B lam
  rw [← e] at u ⊢
  exact (J10.net h.2.1 rfl hw (fun _ m => (u _ m).1)).2.1

end FH.J24
#print axioms FH.J24.balanced
