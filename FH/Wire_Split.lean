/-
Replace a bulk leg by parallel graph edges, carrying the swap bit once.
A zero-current spoke still has one edge, so physical nodes are preserved.
-/
import FH.Wire_Spn
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

def Small (a : Leg d J) : Prop := a.c.1 = -1 ∨ a.c.1 = 0 ∨ a.c.1 = 1

def Leg.withQ (a : Leg d J) (q : Qty) : Leg d J := { a with c := q }

def Leg.split (a : Leg d J) : List (Leg d J) :=
  a.withQ (a.c.1.sign,a.c.2) ::
    List.replicate (a.c.1.natAbs-1) (a.withQ (a.c.1.sign,0))

omit [NeZero d] [NeZero J] in
theorem split_mem {a m : Leg d J} (h : m ∈ a.split) :
    m.p = a.p ∧ m.q = a.q ∧ Small m := by
  have hs : a.c.1.sign = -1 ∨ a.c.1.sign = 0 ∨ a.c.1.sign = 1 := by
    rcases lt_trichotomy a.c.1 0 with hh|hh|hh
    · exact .inl (Int.sign_eq_neg_one_of_neg hh)
    · simp [hh]
    · exact .inr (.inr (Int.sign_eq_one_of_pos hh))
  rw [Leg.split,List.mem_cons,List.mem_replicate] at h
  rcases h with rfl|⟨_,rfl⟩ <;> exact ⟨rfl,rfl,hs⟩

omit [NeZero d] [NeZero J] in
theorem split_length (a : Leg d J) : a.split.length = a.fee := by
  rw [Leg.split,List.length_cons,List.length_replicate,Leg.fee]
  omega

theorem sum_sign (c : Qty) :
    (c.1.sign,c.2) + (c.1.natAbs-1) • ((c.1.sign,0) : Qty) = c := by
  rcases c with ⟨n,b⟩
  apply Prod.ext
  · change n.sign + (n.natAbs-1) • n.sign = n
    rw [nsmul_eq_mul]
    rcases lt_trichotomy n 0 with h|rfl|h
    · rw [Int.sign_eq_neg_one_of_neg h,mul_neg_one];omega
    · simp
    · rw [Int.sign_eq_one_of_pos h,mul_one];omega
  · change b + (n.natAbs-1) • (0:ZMod 2) = b
    exact (congrArg (b+·) (smul_zero _)).trans (add_zero _)

omit [NeZero d] [NeZero J] in
theorem split_net (a : Leg d J) : (a.split.map Leg.net).sum = a.net := by
  let D := atV a.q - atV a.p
  have h (c : Qty) : (a.withQ c).net = D c := rfl
  rw [Leg.split,List.map_cons,List.map_replicate,List.sum_cons,List.sum_replicate,h,h,
    ← map_nsmul,← map_add,sum_sign]
  rfl

structure Fine (G : Finset (MkB d J)) (l : List (Leg d J)) : Prop where
  ok : ∀ a ∈ l, Leg.ok G a
  small : ∀ a ∈ l, Small a
  touch : ∀ m ∈ atoms G, ∃ a ∈ l, a.p = m ∨ a.q = m
  net : (l.map Leg.net).sum = load G
  count : l.length ≤ (heads G).card

omit [NeZero d] [NeZero J] in
theorem flatten (l : List (Leg d J)) :
    (l.flatMap Leg.split).length = (l.map Leg.fee).sum ∧
    ((l.flatMap Leg.split).map Leg.net).sum = (l.map Leg.net).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,split_length,List.map_cons,List.map_append,
      List.sum_append,List.sum_cons,split_net,ih.1,ih.2,and_self]

theorem Diagram.fine (h : Diagram G) : ∃ l, Fine G l := by
  obtain ⟨l,hl,ht,he,hc⟩ := h.route
  obtain ⟨hn,hf⟩ := flatten l
  refine ⟨l.flatMap Leg.split,?_,?_,?_,hf.trans he,hn.le.trans hc⟩
  · intro m hm
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨h₁,h₂,_⟩ := split_mem hs
    unfold Leg.ok
    rw [h₁,h₂]
    exact hl a ha
  · intro m hm
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hm
    exact (split_mem hs).2.2
  · intro m hm
    obtain ⟨a,ha,he⟩ := ht m hm
    exact ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self⟩,he⟩
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Diagram.fine

