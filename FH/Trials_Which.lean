/-
The parent chart is injective. In its one-neighbour interior even testing
for the other endpoint of a crossing event can be done in the lift.
-/
import FH.Trials_Slice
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

omit [NeZero J] in
theorem which_eq (hn : Nest V.1 Q) (hp : Periodic d J z j) {x : Site}
    (hx : x ∈ V.1.sites) :
    which (shift z j Q) d (tp d x) = if x ∈ Q.sites then [x+z] else [] := by
  have hm (v : Site) (hv : v ∈ (shift z j Q).sites) (he : tp d v = tp d x) :
      v = x+z ∧ x ∈ Q.sites := by
    rw [Translate.sites] at hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    rw [hp.spatial] at he
    obtain rfl := tp_injOn V.1 (width V).1.le (width V).2.1.le (hn.sub hu) hx he
    exact ⟨rfl,hu⟩
  split_ifs with hi
  · refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup
      ((Finset.nodup_toList _).filter _) (List.nodup_singleton _)).mpr fun y => ?_)
    simp only [List.mem_filter,Finset.mem_toList,decide_eq_true_iff,List.mem_singleton]
    exact ⟨fun h => (hm y h.1 h.2).1,fun h => h.symm ▸ ⟨(Translate.site _).mpr hi,hp.spatial _⟩⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hy
    exact hi (hm y (Finset.mem_toList.mp h₁) (of_decide_eq_true h₂)).2

variable {L : List (Pl d × Letter × Letter)}
def Pair (L : List (Pl d × Letter × Letter)) (x y : Site) :=
  (∀ u ∈ L, u.1 = tp d x ∨ u.1 = tp d y) ∧ ∃ u ∈ L, u.1 = tp d y

omit [NeZero J] in
theorem far_iff (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (hx : x₀ ∈ Q.sites) (hy : y₀ ∉ Q.sites) (hv : y₀ ∈ V.1.sites)
    (hl : Pair L x₀ y₀) {p : Site} (h₁ : |p.1-x₀.1| ≤ 1) (h₂ : |p.2-x₀.2| ≤ 1) :
    farEnd (shift z j Q) L (p+z) ↔ p = y₀ := by
  constructor
  · rintro ⟨_,u,hu,he,ho⟩
    rcases hl.1 _ hu with h|h
    · exact (ho (h.symm ▸ (hn.spatial hp (hn.sub hx)).mpr hx)).elim
    · rw [hp.spatial,h] at he
      exact tp_injOn V.1 (width V).1.le (width V).2.1.le (hn.nbr x₀ hx p h₁ h₂) hv he.symm
  · rintro rfl
    obtain ⟨u,hu,he⟩ := hl.2
    exact ⟨fun h => hy ((Translate.site _).mp h),u,hu,he.trans (hp.spatial _).symm,
      fun h => hy ((hn.spatial hp hv).mp (he ▸ h))⟩
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.which_eq
#print axioms FH.RiskH.Tests.far_iff

