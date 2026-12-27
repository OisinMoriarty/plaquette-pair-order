/- A free jump can cross the core only at one of two positions
   of the normal translation, independently of both other coordinates. -/
import FH.J15_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}


def atLine (L k cp : ℕ) (o : ℤ) (i : ℕ) (z : ℤ) :=
  wall L k cp o i = z+1 ∨ wall L k cp o i = z+1-width L k

def near (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) : FreeEvent → Prop
  | .move x true .. => atLine Q.L1 k cp o.1 i.1 x.1
  | .move x false .. => atLine Q.L2 k cp o.2 i.2.1 x.2
  | .pin .. => False

lemma crossing (hk : 5 ≤ k) {i : Draw Q.s k cp} {t : ℝ}
    (h : Kc (coreBox (plot Q k cp o i θ) k hk) t e) : near Q k cp o i e := by
  obtain ⟨-,x,hor,a,b,a',b',rfl,m⟩ := h.cross
  obtain ⟨x1,x2,l1,l2⟩ := core_shift Q hk cp o i θ
  cases hor <;>
    simp only [near,atLine,Box.sites,Finset.mem_product,Finset.mem_Ico,x1,x2,l1,l2,
      FH.nbr,if_true,Bool.false_eq_true,if_false] at m ⊢ <;> omega

lemma hv_size (B : Box) (y : Ev) : (hv1 B y).length ≤ 1 := by
  rcases y with ⟨t,e⟩
  cases e <;> simp only [hv1] <;> try split_ifs
  all_goals simp

lemma eq_cnt (n L k cp : ℕ) (h : 1 ≤ cp) (o z : ℤ) :
    (∑ i : Fin n, FH.HX.Sh.ind (wall L k cp o i = z)) ≤ 1 := by
  by_cases hz : ∃ i : Fin n, wall L k cp o i = z
  · obtain ⟨i,hi⟩ := hz
    rw [Finset.sum_eq_single i,ind_t hi]
    · intro j _ hne
      exact ind_f fun hj => hne (inj h (hj.trans hi.symm))
    · simp
  push_neg at hz
  simp [ind_f (hz _)]

lemma lines (n L k cp : ℕ) (h : 1 ≤ cp) (o z : ℤ) :
    (∑ i : Fin n, FH.HX.Sh.ind (atLine L k cp o i z)) ≤ 2 := by
  refine le_trans ?_ ((add_le_add (eq_cnt n L k cp h o (z+1))
    (eq_cnt n L k cp h o (z+1-width L k))).trans_eq (by norm_num))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases a : atLine L k cp o i z
  · rw [ind_t a]
    rcases a with a|a
    · rw [ind_t a];exact le_self_add
    · rw [ind_t a];exact le_add_self
  · rw [ind_f a]; exact zero_le _

end FH.J15
#print axioms FH.J15.crossing
#print axioms FH.J15.lines
