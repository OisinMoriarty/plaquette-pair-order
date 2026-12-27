/-
All graph constraints follow from the chart, including the source sign
rule, absence of isolated vertices, and both uncut-end conditions.
-/
import FH.Charts_Count
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

omit [NeZero d] [NeZero J] in
theorem uncut (Q : Box) (m : MkB d J) (a : Site) (t : ℝ) (b b' : Letter) (s j : ℤ) :
    lift Q m ≠ .phys a t b b' s (some j) := by cases m <;> simp [lift]

theorem valid (hD : Diagram G) (h : Fine G l) (hi : AllIn V l) :
    FHGR.U.GraphW V.1 (graph V.1 l) := by
  refine ⟨fun e => h.small _ (List.get_mem l e),?_,?_,?_,fun v _ => incident l v,
    ?_,?_,fun v _ => rule _ h v,incident l,?_,?_⟩
  · intro e
    have ht := hi (start l e)
    have hh := hi (stop l e)
    rw [code_start] at ht
    rw [code_stop] at hh
    exact edgeKind (h.ok _ (List.get_mem l e)).2.2 ht hh
  · intro e
    change Fin l.length at e
    dsimp only [graph,edge,endAt]
    norm_num [η]
  · intro v
    dsimp only [graph]
    rw [src_eq]
    exact hD.src _ (included h (in_nodes _ _))
  · intro v a t b b' s j he
    exact (uncut V.1 (code l v) _ _ _ _ _ _ he).elim
  · intro v v' hn hv hv' hx ht
    exact hn (code_inj l (distinct hD (included h (in_nodes l v)) (included h (in_nodes l v'))
      (hi v) (hi v') hv hv' hx ht))
  · intro v a t b b' s j he
    exact (uncut V.1 (code l v) _ _ _ _ _ _ he).elim
  · intro e
    simp only [graph,edge,code_start,code_stop]
    exact ⟨clean_end _ _,clean_end _ _⟩

def InteriorDepth (V : CbB d J) (G : Finset (MkB d J)) :=
  ∀ m ∈ G, V.1.s/6 ≤ dep V.1 m.cell

def Built (V : CbB d J) (G : Finset (MkB d J)) :=
  ∃ Γ, Presents V G Γ ∧ Supported G Γ

theorem build (hD : Diagram G) (hd : InteriorDepth V G) : Built V G := by
  obtain ⟨l,h⟩ := hD.fine
  have hq := fun v => placed V.1 (live h (in_nodes l v)) (hd _ (included h (in_nodes l v)))
  have hi : AllIn V l := fun v => deep_in (hq v).1
  refine ⟨graph V.1 l,⟨units_read h hi,sources h hi,h.count,valid hD h hi,?_,fun v => (hq v).1⟩,?_⟩
  · exact fun e => ⟨hi (start l e),hi (stop l e)⟩
  · exact fun v => ⟨code l v,included h (in_nodes _ _),(hq v).2.trans (by norm_num)⟩
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.valid
#print axioms FH.RiskH.Charts.build

