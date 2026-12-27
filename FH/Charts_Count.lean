/-
The chosen enumeration of used endpoints lists exactly the original
matrix units, preserving their multiplicities as well as the pin count.
-/
import FH.Charts_Ordinary
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

theorem enum (l : List (Leg d J)) :
    ((List.finRange (size l)).map (code l)).Perm (nodes l).toList := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (code_inj _))
    (Finset.nodup_toList _)).mpr fun m => ?_
  rw [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact in_nodes _ _
  · intro hm
    refine ⟨number l ⟨m,hm⟩,List.mem_finRange _,?_⟩
    simp [code]

theorem filter_units (L : List (MkB d J)) :
    L.filterMap MkB.act = (L.filter fun m => m.act.isSome).filterMap MkB.act := by
  induction L with
  | nil => rfl
  | cons a L ih => cases a <;> simp [MkB.act,ih]

theorem fewer [NeZero d] [NeZero J] (h : Fine G l) : (unB (nodes l)).Perm (unB G) := by
  rw [unB,unB,filter_units,filter_units G.toList]
  refine List.Perm.filterMap _ ?_
  refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    ((Finset.nodup_toList _).filter _)).mpr fun m => ?_
  simp only [List.mem_filter,Finset.mem_toList]
  exact ⟨fun p => ⟨included h p.1,p.2⟩,
         fun p => ⟨touched h (Finset.mem_filter.mpr p),p.2⟩⟩

variable [NeZero d] [NeZero J]
def AllIn (V : CbB d J) (l : List (Leg d J)) :=
  ∀ v, (lift V.1 (code l v)).In V.1

theorem mapped (hin : AllIn V l) (L : List (Fin (size l))) :
    (L.filterMap fun v => (lift V.1 (code l v)).timed?) =
    ((L.map (code l)).filterMap MkB.act).map (unitOf V.1 J) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,represented (hin a)]
    cases ((code l a).act) <;> simp [ih]

theorem units_read (h : Fine G l) (hin : AllIn V l) :
    Units V.1 G (units V.1 (graph V.1 l)) := by
  dsimp only [units,graph,Marked.Units]
  rw [List.filter_eq_self.mpr (fun v _ => decide_eq_true (hin v))]
  rw [mapped hin]
  exact List.Perm.map _ ((List.Perm.filterMap _ (enum l)).trans (fewer h))

omit [NeZero d] [NeZero J] in
theorem src_eq (Q : Box) (m : MkB d J) : (lift Q m).src = m.src := by cases m <;> rfl

theorem sources (h : Fine G l) (hin : AllIn V l) :
    FHG.nSrc V.1 (graph V.1 l) = srcs G := by
  unfold FHG.nSrc srcs
  refine Finset.card_bij (fun v _ => code l v) ?_ (fun _ _ _ _ he => code_inj l he) ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨included h (in_nodes _ _),?_⟩
    rw [← src_eq V.1]
    exact (Finset.mem_filter.mp hv).2.2
  · intro m hm
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hm
    have hu : m ∈ atoms G := by
      cases m with
      | ps | ed => contradiction
      | un => exact Finset.mem_filter.mpr ⟨hm,rfl⟩
    let v := number l ⟨m,touched h hu⟩
    have hv : code l v = m := by simp [code,v]
    refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin v,?_⟩,hv⟩
    change (lift V.1 (code l v)).src ≠ 0
    rw [src_eq,hv]
    exact hn
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.units_read
#print axioms FH.RiskH.Charts.sources

