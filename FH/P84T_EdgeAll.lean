/-
Induction on the number of edges when no flag is left. What stays open is
exactly the terminal cut and the screened trial on the torus.
-/
import FH.P84T_EdgeStep
import FH.P84T_Short
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.RiskF (expE)
open FH.P84R (expW paid)
open FHG (Fld Fix3 Par Model prm Hof)
open FHGR.U (Adm3 Loc7)

theorem deep_in {Q : Box} {x : V3} {a : ℝ} (h : Q.deep x a) (v : FHG.Node)
    (n : FHG.pt v ∈ Q3 x 8) (l : 9 ≤ a) : v.In Q := by
  have near (t : ℝ) (b : |t-v.time| ≤ 1) : ((v.site.1:ℝ),(v.site.2:ℝ),t) ∈ Q.set := by
    refine h ⟨n.1.trans (by linarith),n.2.1.trans (by linarith),?_⟩
    have c : |v.time-x.2.2| ≤ 8 := n.2.2
    exact (abs_sub_le t v.time x.2.2).trans (by linarith)
  obtain ⟨a₁,a₂,a₃,a₄,s,_⟩ := near (v.time-1) (by norm_num)
  obtain ⟨_,_,_,_,_,t⟩ := near (v.time+1) (by norm_num)
  dsimp only at a₁ a₂ a₃ a₄ s t
  refine ⟨?_,by linarith,by linarith⟩
  rw [mem_s]
  have b₁ : (Q.x1:ℝ) < v.site.1+1 := by linarith
  have b₂ : (v.site.1:ℝ) < Q.x1+Q.L1 := by linarith
  have b₃ : (Q.x2:ℝ) < v.site.2+1 := by linarith
  have b₄ : (v.site.2:ℝ) < Q.x2+Q.L2 := by linarith
  have c₁ : Q.x1 < v.site.1+1 := by exact_mod_cast b₁
  have c₂ : v.site.1 < Q.x1+Q.L1 := by exact_mod_cast b₂
  have c₃ : Q.x2 < v.site.2+1 := by exact_mod_cast b₃
  have c₄ : v.site.2 < Q.x2+Q.L2 := by exact_mod_cast b₄
  omega

namespace Arena
variable {c : Arena} {x : V3} {u : ℝ} {Q : Box}

/-- the point at which an edge is attacked -/
def mark (c : Arena) (e : Fin c.G.E) : V3 := FHG.pt (tip c.G e false)

theorem mark_dom (e : Fin c.G.E) : FH.P84R.Dom c.d c.J (c.mark e) :=
  dom_node (c.A.dom _)

theorem mark_full (e : Fin c.G.E) (p : Opened c (c.mark e) u Q) :
    0 < FHG.nFull Q (c.localGraph (c.mark e) u) := by
  have f := p.fit
  have m := c.A.mates e (-c.A.wind e false)
  have z : c.A.endAt e (-c.A.wind e false) false = tip c.G e false := by
    change image c.d c.J (-c.A.wind e false + c.A.wind e false) _ = _
    rw [neg_add_cancel,image_zero]
  have l : 9 ≤ u/20 := by linarith [f.low]
  have a : (tip c.G e false).In Q :=
    deep_in f.deep _ (RiskF.center_mem3 _ (by norm_num)) l
  have b : (c.A.endAt e (-c.A.wind e false) true).In Q := by
    refine deep_in f.deep _ ?_ l
    rw [z] at m
    first | exact m | exact RiskF.spot_swap m
  change 0 < FHG.nFull Q (Cut.localG c.A _)
  rw [p.valid.toCut.full_count]
  refine Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · exact ⟨-c.A.wind e false + c.A.wind e false,by rw [neg_add_cancel,image_zero]; exact a⟩
  · exact ⟨_,b⟩

variable [FHGR.U.Item3] {M : Model} {X : Fix3} {q : Par} {μ m g Clow C' ε Cs C4 D R : ℝ}
  {k : ℕ} {y : Fld}

/-- the edge setting passes to every cut arena -/
theorem Edges.next (h : Edges c M X q μ m g k y ε Cs C4 D R) (p : Opened c x u Q) :
    Edges (p.remainder [] (owed q.Λ p.valid.toCut.after.graph)) M X q μ m g k y ε Cs C4 D R :=
  { h with none_ := rfl, cost := rfl, charge := fun _ => h.charge _ }

/-- INPUT 1: the cut at the last side, (B16) and (Ta) -/
def Terminal (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld) (ε Cs C4 D R : ℝ) : Prop :=
  ∀ c : Arena, Edges c M X q μ m g k y ε Cs C4 D R → ∀ e B,
    (∀ Q, ∀ p : Opened c (c.mark e) D Q,
      (p.remainder [] (owed q.Λ p.valid.toCut.after.graph)).total none ≤ B) →
    c.Exit none (c.mark e) D B

/-- INPUT 2: Theorem B.13 on the torus, for one fresh flag and no other -/
def Screen (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld) (ε Cs C4 D R : ℝ) : Prop :=
  ∀ c : Arena, Edges c M X q μ m g k y ε Cs C4 D R → ∀ e v, D ≤ v → v ≤ R → R < c.P.K*v →
    c.total (some (FH.P84R.fresh (c.mark e) v)) ≤
      (7/8) * FHG.Zper c.P c.g c.y c.Φ c.d c.J

theorem total_empty (h : Edges c M X q μ m g k y ε Cs C4 D R) (z : c.G.E = 0) :
    c.total none = FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
  have e := empty c.A.live z
  have k₀ : c.cost = 0 := by rw [h.cost,owed,z]; simp
  unfold total val base
  have f : (fun t => probes c.A c.L c.P c.H c.Fl t * c.test none t) = fun _ => 1 := by
    funext t
    rw [h.none_]
    simp [probes,test]
  rw [k₀,f,e,FH.P84R.expW_zero,one_mul]
  rfl

/-- (G18) without flags, CONDITIONAL on `Terminal` and `Screen`. -/
theorem edges_all (loc : ∀ u, D ≤ u → u ≤ R → Loc7 actual M X q Clow C' μ m k y g u)
    (l₁ : 1024 ≤ D) (l₂ : (X.X.P₀.B:ℝ) ≤ D) (l₃ : D ≤ R)
    (term : Terminal M X q μ m g k y ε Cs C4 D R) (scr : Screen M X q μ m g k y ε Cs C4 D R) :
    ∀ c : Arena, Edges c M X q μ m g k y ε Cs C4 D R →
      c.total none ≤ FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
  intro c h
  induction n : c.G.E using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos c.G.E with z|z
  · exact (total_empty h z).le
  let e : Fin c.G.E := ⟨0,z⟩
  have next : ∀ u Q, ∀ p : Opened c (c.mark e) u Q,
      (p.remainder [] (owed q.Λ p.valid.toCut.after.graph)).total none ≤
        FHG.Zper c.P c.g c.y c.Φ c.d c.J := fun u Q p =>
    ih _ (n ▸ edges_drop p (mark_full e p)) _ (h.next p) rfl
  exact edge_step h loc (mark_dom e) l₁ (by rw [h.eP]; exact l₂) l₃
    (fun u Q _ _ p => next u Q p) (term c h e _ fun Q p => next D Q p) (scr c h e)

#print axioms mark_full
#print axioms total_empty
#print axioms edges_all
end Arena
end P84T
