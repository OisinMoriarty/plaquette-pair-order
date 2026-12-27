/-
Ordinary halves agree up to the permutation that sorts the free-event
times after rotation. Original exterior events and marked units contribute
no halves to the lifted interior wall.
-/
import FH.Trials_One
import FH.Trials_Words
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
variable {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)}

theorem ord_halves (Q : Box) (l : FHG.FreeList) :
    FHG.halves Q l = (List.finRange l.1).flatMap fun i => ordinary Q (l.2.1 i) (l.2.2 i) := by
  unfold FHG.halves
  apply congrArg (fun f : Fin l.1 → List Action => (List.finRange l.1).flatMap f)
  funext i
  cases l.2.2 i <;> rfl

theorem order_perm (σ : Equiv.Perm (Fin n)) : (List.finRange n).Perm ((List.finRange n).map σ) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
    ((List.nodup_finRange _).map σ.injective)).mpr fun i => ?_
  simp only [List.mem_finRange,List.mem_map,true_and,true_iff]
  exact σ.surjective i

theorem actions (hn : Nest V.1 Q) (hp : Periodic d J z j) (hr : Rok V.1 e)
    (G : Finset (MkB d J)) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d)
    (ht : ts ∈ Ti V.1 J n) (σ : Equiv.Perm (Fin n)) :
    let B := shift z j Q
    (rcB B (extC B (filled V G e ev w ts) G)).acts.Perm
      ((FHG.halves Q (fl V.1 J ts ev σ)).map (move z j)) := by
  let B := shift z j Q
  dsimp only
  rw [slips]
  refine ((filled_perm V G e ev w ts).flatMap_right _).trans ?_
  have he : (acs e.2.2.1).flatMap (slip B J) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ h => slip_ext hn hp hr h
  have hm : (unB G).flatMap (slip B J) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ h => slip_mark B h
  rw [List.flatMap_append,List.flatMap_append,hm,he,List.nil_append,List.append_nil,
    adds,List.ofFn_eq_map,List.flatMap_map]
  refine ((order_perm σ).flatMap_right _).trans (List.Perm.of_eq ?_)
  rw [List.flatMap_map,ord_halves,List.map_flatMap]
  unfold fl
  apply congrArg (fun f : Fin n → List Action => (List.finRange n).flatMap f)
  funext i
  exact slip_free hn hp (ev (σ i)) (ht.1.1 (σ i))

theorem related (h : adC s.P s.g V.1 e) (hG : Interior V.1 G)
    (hU : Units V.1 G (units V.1 Γ)) (ht : ts ∈ Ti V.1 J n)
    (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n))
    (hn : Nest V.1 Q) (hp : Periodic d J z j) (hy : Typical Q J (filled V G e ev w ts))
    (hX : ∀ i, ¬ FHG.Crossing Q Γ i) :
    let B := shift z j Q
    Related Q z j (readIn s V e Γ (fl V.1 J ts ev σ) Q)
      (rcB B (extC B (filled V G e ev w ts) G)) := by
  obtain ⟨hl,hu⟩ := words h hG hU ht hf hc hk σ hn hp hy
  refine ⟨hl,hu,?_⟩
  have h₀ : FHG.capsOf s.rk Q Γ = [] := by simp [FHG.capsOf,hX]
  simp only [readIn,FHG.candRec,h₀,List.append_nil]
  exact actions hn hp h.1 G ev w ht σ

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.related

