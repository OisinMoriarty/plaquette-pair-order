/-
FH.An_Inner. Every shifted vertex in an inner box belongs to the middle three periods in each coordinate.
-/
import FH.An_Rule
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000

theorem lift_cases (G : FHG.Graph) (i : Fin (keys.length*G.N+1)) :
    i = Fin.last _ ∨ ∃ (c : Copy) (j : Fin G.N), c ∈ keys ∧ i = ix G c j := by
  refine Fin.lastCases ?_ (fun w => ?_) i
  · exact Or.inl rfl
  obtain ⟨⟨a,v⟩,rfl⟩ := (finProdFinEquiv (m:=keys.length) (n:=G.N)).surjective w
  refine Or.inr ⟨keys.get a,v,List.get_mem _ _,?_⟩
  have h : ∃ j : Index, keys.get j = keys.get a := ⟨a,rfl⟩
  rw [ix,dif_pos h,nd2.get_inj_iff.mp h.choose_spec]

theorem last (d J : ℕ) (G : FHG.Graph) :
    (liftWindow d J G).node (Fin.last (keys.length*G.N)) = dummy d J := by
  unfold liftWindow
  simp only [Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true]
  rfl

def Inner (d J : ℕ) (Q : Box) : Prop := ∀ a : FHG.Node, a.In Q →
  (- (d:ℤ) ≤ a.site.1 ∧ a.site.1 < 2*d) ∧
  (- (d:ℤ) ≤ a.site.2 ∧ a.site.2 < 2*d) ∧
  (- (J:ℝ) ≤ a.time ∧ a.time < 2*J)

theorem shift_int {z k a : ℤ} (p : 0 ≤ z ∧ z < a) (t : -a ≤ z+k*a ∧ z+k*a < 2*a) :
    -1 ≤ k ∧ k ≤ 1 := by
  have u : 0 ≤ a := by omega
  constructor
  · by_contra! b
    have := mul_le_mul_of_nonneg_right (show k ≤ -2 by omega) u
    linarith
  · by_contra! b
    have := mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) u
    linarith

theorem shift_tm {z a : ℝ} {k : ℤ} (p : 0 ≤ z ∧ z < a)
    (t : -a ≤ z+k*a ∧ z+k*a < 2*a) : -1 ≤ k ∧ k ≤ 1 := by
  have u : 0 ≤ a := by linarith
  constructor
  · by_contra! b
    have := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ -2 by exact_mod_cast (show k ≤ -2 by omega)) u
    linarith
  · by_contra! b
    have := mul_le_mul_of_nonneg_right (show 2 ≤ (k:ℝ) by exact_mod_cast (show 2 ≤ k by omega)) u
    linarith

theorem factor (d J : ℕ) (c : Copy) (w : FHG.Node) :
    (shNode d J c w).site = (w.site.1+c.1*d,w.site.2+c.2.1*d) ∧
    (shNode d J c w).time = w.time + c.2.2*J := by
  cases w <;> simp [shNode,FHG.Node.site,FHG.Node.time]

theorem inside (h : FHG.GraphOkT d J G) (u : Inner d J Q)
    {c : Copy} {v : Fin G.N} (x : (shNode d J c (G.node v)).In Q) : c ∈ cps 1 := by
  have w := u _ x
  rw [(factor _ _ _ _).1,(factor _ _ _ _).2] at w
  obtain ⟨z,t⟩ := h.dom v
  rw [R4.mem_bx] at z
  rw [R4.mem_cps (by norm_num)]
  exact ⟨shift_int z.1 w.1,shift_int z.2 w.2.1,shift_tm t w.2.2⟩

#print axioms lift_cases
#print axioms last
#print axioms inside
end FHG.Anchor
