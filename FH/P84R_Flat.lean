/-
The marked slab keeps precisely the children’s flag lists, including a
zero-premium test on a selected cube. No separation is needed between
that test and the paid flags in this cut.
-/
import FH.P84R_Seam
import FH.P84R_Account
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FH.T (pull tG tX tF)
open FH.QG.SH.MF (Retain zw_cut)
variable {α β : Type} {L ℓ : ℕ} {w : World} {lam : Record} {G : FHG.Graph}

def flatten (I : Finset α) (f : α → List β) := I.toList.flatMap f

theorem flatten_prod {M : Type} [CommMonoid M] (I : Finset α) (f : α → List β)
    (g : β → M) :
    ((flatten I f).map g).prod = ∏ i ∈ I, ((f i).map g).prod := by
  have h : ∀ t : List α, ((t.flatMap f).map g).prod =
      (t.map fun i => ((f i).map g).prod).prod := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih => rw [List.flatMap_cons,List.map_append,List.prod_append,ih];rfl
  rw [flatten,h,← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem flatten_sum {M : Type} [AddCommMonoid M] (I : Finset α) (f : α → List β)
    (g : β → M) :
    ((flatten I f).map g).sum = ∑ i ∈ I, ((f i).map g).sum := by
  have h : ∀ t : List α, ((t.flatMap f).map g).sum =
      (t.map fun i => ((f i).map g).sum).sum := by
    intro t
    induction t with
    | nil => simp
    | cons a t ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih];rfl
  rw [flatten,h,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

theorem expW_sum (I : Finset α) (f : α → ℝ) :
    (∏ i ∈ I, expW (f i)) = expW (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simp [expW_zero]
  | @insert i I m ih => rw [Finset.prod_insert m,Finset.sum_insert m,ih,expW_add]

def World.cell (w : World) (Q : Box) (lam : Record) (G : FHG.Graph) (Fl : List FHG.Flag) :=
  FHG.Zw (pull w.rk) w.P 0 0 w.Φ .open_ Q lam G ⊤ Fl (fun _ => 1)

def World.zeroCase (w : World) : Case :=
  ⟨w.P,0,w.Λ,w.r₀,⊤,⊤,w.Φ,w.L⟩

theorem World.rate (w : World) : w.zeroCase.g = 0 := by
  simp [zeroCase,Case.g,gOf]

namespace Board
variable (v : Board L ℓ)

def Interior (Fi : Index → List FHG.Flag) :=
  ∀ i ∈ pieces L ℓ, ∀ e ∈ Fi i, 256 ≤ e.r ∧ (v.piece i).gdeep e.x (16*e.r)

theorem retain (Fi : Index → List FHG.Flag) (h : v.Interior Fi) :
    Retain (pieces L ℓ) v.piece ((flatten (pieces L ℓ) Fi).map tF)
      (fun i => (Fi i).map tF) 0 := by
  constructor
  · intro i m F j
    obtain ⟨e,k,rfl⟩ := List.mem_map.mp j
    exact h i m e k
  · intro p _
    simp only [List.map_map]
    exact (flatten_prod _ _ _).le
  simp only [QG.SH.MF.premium,zero_add,List.map_map]
  exact (flatten_sum _ _ _).le

theorem cut [FHGR.U.Item3] (hm : K.RkM w.rk) (hΦ : FHGR.U.PotOkM w.P.ε₀ w.Φ)
    (hG : FHG.GraphOk v.slab G) (hw : FHG.Unrestr v.slab lam)
    (price : ∀ e, 24 ≤ (G.edge e).charge)
    (Fi : Index → List FHG.Flag) (h : v.Interior Fi) (y : Index → ℝ)
    (localPrice : ∀ i ∈ pieces L ℓ, ∀ r, FHG.Unrestr (v.piece i) r →
      w.cell (v.piece i) r G (Fi i) ≤ expW (y i)) :
    w.cell v.slab lam G (flatten (pieces L ℓ) Fi) ≤
      expW (seam w.P.τ*(L:ℝ)^2 + ∑ i ∈ pieces L ℓ, y i) := by
  have sub : ∀ i ∈ pieces L ℓ, ∀ r, Unrestr (v.piece i) r →
      Zw w.rk w.zeroCase.P w.zeroCase.g 0 w.zeroCase.Φ .open_ (v.piece i) r
        (tG G) w.zeroCase.H ((Fi i).map tF) (fun _ => 1) ≤ expW (y i) := by
    intro i m r h
    rw [w.rate]
    have p := localPrice i m r h
    rw [World.cell,← FH.T.zw_eq] at p
    exact p
  rw [World.cell,← FH.T.zw_eq,← w.rate,← expW_add,← expW_sum]
  have z := zw_cut (c:=w.zeroCase) (E:=.open_) (lam:=lam) (b:=0)
    (K.measOk_of hm) v.division (FH.T.U.potOk_iff.mp hΦ) trivial hw
    ((FH.T.graphOk_iff _ _).mp hG) (by simp [n3]) (fun e _ => price e)
    (v.retain Fi h) v.moves sub
  exact z.trans (mul_le_mul' (expW_le (v.seam_price (c:=w.zeroCase) hΦ.small)) le_rfl)

#print axioms flatten_prod
#print axioms flatten_sum
#print axioms expW_sum
#print axioms retain
#print axioms cut
end Board
end FH.P84R
