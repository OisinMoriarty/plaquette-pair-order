/-
On valid times, reflection preserves the density of the unobserved open transfer matrix at the transposed indices.
-/
import FH.DT_MirrorWeight
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


def forbidden (π : List Timed) : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ) ∪ ((π.map Timed.t).toFinset : Set ℝ)

theorem forbidden_small (π : List Timed) : (forbidden π).Countable :=
  (Set.countable_range _).union (Finset.finite_toSet _).countable

theorem path (hπ : Side Q π) (h : Srt L)
    (k : ∀ e ∈ L, e.1 ∉ forbidden π) (p : run (order π L) w = some v) :
    PathOk (order π L) w v := by
  refine ⟨?_,?_,thin_order hπ.thin L,p⟩
  · have d : (π ++ L.map FH.HX.Cu.tmE).Pairwise (fun x y => x.t ≠ y.t) := by
      rw [List.pairwise_append,List.pairwise_map]
      refine ⟨hπ.ne,h.imp (fun m => m.ne),?_⟩
      intro q hq y hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.1 hy
      intro a
      exact k e he (Or.inr (List.mem_toFinset.2 (List.mem_map.2 ⟨q,hq,a⟩)))
    have u := (chron_perm _).symm.pairwise d fun a => a.symm
    exact ((chron_le _).and u).imp fun ⟨a,b⟩ => lt_of_le_of_ne a b
  · intro q hq j
    rcases List.mem_append.1 ((chron_perm _).mem_iff.1 hq) with b|b
    · exact hπ.nint _ b j
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 b
    exact fun a => k e he (Or.inl ⟨j,a.symm⟩)

theorem density_le (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hπ : Side Q π) (h : Srt L) (k : ∀ e ∈ L, e.1 ∉ forbidden π)
    (j : ℤ) (x y : XR Q.sites) :
    density P Φ Q π L x y ≤ density P Φ (flipBox j Q) (π.map (act j)) (turn j L) y x := by
  by_cases d : density P Φ Q π L x y = 0
  · exact d.le.trans bot_le
  obtain ⟨valid,ran⟩ := hits hπ.region d
  have p := path hπ h k ran
  have e := turn_order p.strict j
  have r : run (order (π.map (act j)) (turn j L)) (exw Q.sites y) = some (exw Q.sites x) := by
    rw [e]
    exact p.reverse_run j
  rw [value valid ran,value (Q:=flipBox j Q) (x:=y) (y:=x) (valid_turn valid j) r,
    factor_turn,e]
  exact le_of_eq (congrArg (fun t => er (factor P L) * er (Real.exp t))
    (p.expo hΦ ch j Q P).symm)

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.density_le

