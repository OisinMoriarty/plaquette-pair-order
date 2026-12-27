/-
The torus potential summed over the domain centered at a cut. It is the same
number for every choice of representatives, markers included.
-/
import FH.P84T_Soft
noncomputable section
namespace P84T
open FH FHG FH.HX.Cu FH.DT Classical
open FH.R4 hiding Srt
open FH.P84A
variable {d J : ℕ} {V : Box} {G : FHG.Graph} {T : List Timed} {i : PA.KT d}
  {A X : Finset Cell} {o : Offset} {L : History} {M : FHG.Marks} {z : Cell}
  {Φ : FHG.MPot} {ε : ℝ}

def TM (Φ : FHG.MPot) (d J : ℕ) (A : Finset Cell) (L : History) (M : FHG.Marks) : ℝ :=
  ∑' X, kap d J A X * Φ X L M

theorem phi_domain (Φ : FHG.MPot) (d J : ℕ) (w : Word) (l : List Timed) (M : FHG.Marks) :
    PhiT Φ d J w l M = TM Φ d J (tcells d J) (liftH d J w l) (liftM d J M) := by
  unfold PhiT TM kap
  exact tsum_congr fun X => by split_ifs <;> simp

theorem kap_cells (d J : ℕ) (A X : Finset Cell) :
    kap d J A X = ∑ z ∈ A, kap d J {z} X := by
  by_cases h : X.Nonempty ∧ 4*cdiam X < min d J
  · have e (z : Cell) : ((X ∩ {z}).card : ℝ) = if z ∈ X then 1 else 0 := by
      split_ifs with m
      · rw [Finset.inter_singleton_of_mem m]; simp
      · rw [Finset.inter_singleton_of_notMem m]; simp
    simp only [kap,if_pos h,e]
    rw [← Finset.sum_div,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      Finset.filter_mem_eq_inter,Finset.inter_comm]
  · simp only [kap,if_neg h,Finset.sum_const_zero]

theorem kap_move (d J : ℕ) (a : Site) (j : ℤ) (z : Cell) (X : Finset Cell) :
    kap d J {shC a j z} (shiftCells a j X) = kap d J {z} X := by
  unfold kap
  rw [diam_sh]
  simp only [show shiftCells a j X = X.image (shC a j) from rfl,Finset.image_nonempty]
  rw [← Finset.image_singleton (f:=shC a j),← Finset.image_inter _ _ (shC_inj a j),
    Finset.card_image_of_injective _ (shC_inj a j),Finset.card_image_of_injective _ (shC_inj a j)]

section
variable (p : Soft ε Φ)
include p

theorem terms_ok (d J : ℕ) (A : Finset Cell) (L : History) (M : FHG.Marks) :
    Summable fun X => kap d J A X * Φ X L M :=
  Soft.sum_ok p A L M _ (kap_le d J A) fun _ _ h => (kap_mem h).2

theorem sum_cells (d J : ℕ) (A : Finset Cell) (L : History) (M : FHG.Marks) :
    TM Φ d J A L M = ∑ z ∈ A, TM Φ d J {z} L M := by
  unfold TM
  rw [← Summable.tsum_finsetSum fun z _ => terms_ok p d J {z} L M]
  exact tsum_congr fun X => by rw [kap_cells,Finset.sum_mul]

theorem cell_period (loose : Loose Φ) (hd : Even d)
    (g : Regular d J T) (b : Based d J G) (hp : 0 < d) (hJ : 0 < J)
    (c : run (primary d T) (perW i) = some (perW i))
    (r : ∀ X, kap d J {z} X ≠ 0 → Exposed d J X)
    (s : ∀ X, kap d J {shC (spaceT d o) (clockT J o) z} X ≠ 0 → Exposed d J X) :
    TM Φ d J {shC (spaceT d o) (clockT J o) z} (liftH d J (perW i) T) (liftM d J G.marks) =
      TM Φ d J {z} (liftH d J (perW i) T) (liftM d J G.marks) := by
  unfold TM
  rw [← (FH.KG.shX (spaceT d o) (clockT J o)).tsum_eq]
  refine tsum_congr fun X => ?_
  change kap d J _ (shiftCells _ _ X) * Φ (shiftCells _ _ X) _ _ = _
  rw [kap_move]
  by_cases h : kap d J {z} X = 0
  · rw [h,zero_mul,zero_mul]
  have x0 := r X h
  have x1 := s (shiftCells (spaceT d o) (clockT J o) X) (by rwa [kap_move])
  have e : Even (d:ℤ) := by exact_mod_cast hd
  congr 1
  rw [← p.periods (spaceT d o) (clockT J o) X _ _ (e.mul_left _) (e.mul_left _)]
  exact (loose.reads _ _ _ _ _ (history_period g hp hJ c x0 x1) (b.same_period hp hJ x0 x1)).symm

theorem reroot (loose : Loose Φ) (hd : Even d) (q : Centered d J V)
    (g : Regular d J T) (b : Based d J G)
    (c : run (primary d T) (perW i) = some (perW i)) :
    PhiT Φ d J (perW i) T G.marks =
      TM Φ d J (regionT d J V) (liftH d J (perW i) T) (liftM d J G.marks) := by
  rw [phi_domain,sum_cells p,sum_cells p d J (regionT d J V),
    ← region_sum q.toPlace fun z => TM Φ d J {z} (liftH d J (perW i) T) (liftM d J G.marks)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have sub {A : Finset Cell} {z : Cell} (h : z ∈ A) {X : Finset Cell}
      (k : kap d J {z} X ≠ 0) : kap d J A X ≠ 0 := by
    obtain ⟨m,y,hy,yx⟩ := kap_mem k
    rw [Finset.mem_singleton.mp hy] at yx
    rw [kap,if_pos ⟨⟨z,yx⟩,m⟩]
    exact div_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
      ⟨z,Finset.mem_inter.mpr ⟨yx,h⟩⟩).ne') (by exact_mod_cast (Finset.card_pos.mpr ⟨z,yx⟩).ne')
  rw [← center_cell]
  refine cell_period p loose hd g b q.pos q.hJ c (fun X k => q.exposed (sub hz k)) fun X k => ?_
  rw [center_cell] at k
  exact exposed_base (sub (reducedC_in q.pos q.hJ z) k)
end

#print axioms kap_cells
#print axioms cell_period
#print axioms reroot
end P84T
