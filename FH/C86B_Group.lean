/-
H.8. A fixed witness for a PB.Spn family of disjoint primitives, explicit
so the same witness can be used in a coefficient, at every time and in
every row. Both PM presentations are covered by the same argument.
-/
import FH.C86B_Vertex

open FH.PA FH.PB FH.HI FH.AR FH.R6 MeasureTheory
noncomputable section
namespace FH.C86B
open Classical

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {κ : ℝ}
  {I : Finset (Piece b ε P hor d J κ)} {G : Finset (MkB d J)}
  {e : ExB d J} {ω : Hs d}

structure Witness (Q : Box) (I : Finset (Piece b ε P hor d J κ))
    (G : Finset (MkB d J)) : Prop where
  visible : ∀ p ∈ I, Visible p
  deep : ∀ p ∈ I, Deep p Q
  apart : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (supp p) (supp q)
  eq : G = I.biUnion marks

variable {Q : Box}

theorem from_spn {X : Finset (RC d J)} (hX : ∀ c ∈ X, 0 < dep Q c)
    (h : PB.Spn (F0B b ε P hor d J κ 0) X G) :
    ∃ I : Finset (Piece b ε P hor d J κ), Witness Q I G := by
  obtain ⟨I,hv,ha,eq⟩ := h
  exact ⟨I,fun p hp => (hv p hp).2,fun p hp c hc => hX c ((hv p hp).1 hc),ha,eq⟩

theorem from_spnC {X : Finset (RC d J)} (hX : ∀ c ∈ X, 0 < dep Q c)
    (h : PB.Spn (famC (F0B b ε P hor d J κ 0)) X G) :
    ∃ I : Finset (Piece b ε P hor d J κ), Witness Q I G :=
  from_spn hX h

theorem Witness.inside (hw : Witness Q I G) : ∀ z ∈ G, 0 < dep Q z.cell := by
  intro z hz
  rw [hw.eq] at hz
  obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.1 hz
  exact hw.deep p hp _ (marks_in p z hz)

theorem Witness.sources (hw : Witness Q I G) (h : On P Q G e ω)
    (p) (hp : p ∈ I) : ∀ z ∈ marks p, z.src = 0 := by
  intro z hz
  apply h.source z
  rw [hw.eq]
  exact Finset.mem_biUnion.2 ⟨p,hp,hz⟩

theorem Witness.markPrefix_sum (hw : Witness Q I G) (x : Pl d) (t : ℝ) :
    markPrefix G x t = ∑ p ∈ I, markPrefix (marks p) x t := by
  have ha : (I : Set (Piece b ε P hor d J κ)).PairwiseDisjoint marks := by
    intro p hp q hq hne
    exact Finset.disjoint_left.2 fun z hz hz' =>
      Finset.disjoint_left.1 (hw.apart p hp q hq hne) (marks_in p z hz) (marks_in q z hz')
  unfold markPrefix
  rw [hw.eq, Finset.sum_biUnion ha, Int.cast_sum]

def charge (Q : Box) (ω : Hs d) (I : Finset (Piece b ε P hor d J κ)) (x : Pl d) (u : ℝ) : ℝ :=
  proxy Q J ω x u + ∑ p ∈ I, extra p x u

def flow (Q : Box) (ω : Hs d) (I : Finset (Piece b ε P hor d J κ)) (h₂ : 2 ≤ d)
    (i : HI.Link d) (u : ℝ) : ℝ :=
  freeC Q J ω i u + ∑ p ∈ I, extraC p h₂ i u

theorem Witness.defect (hw : Witness Q I G) (h : On P Q G e ω) (hD : D.Good)
    (h₂ : 2 ≤ d) (g : HI.Site d → ℝ) (s t : ℝ) :
    (∑ x, g x * ((∑ p ∈ I, extra p (vP d x) t) - (∑ p ∈ I, extra p (vP d x) s))) -
    (∑ i : HI.Link d, (g i.snd - g i.fst) *
      ((∑ p ∈ I, extraC p h₂ i t) - (∑ p ∈ I, extraC p h₂ i s))) =
    -(∑ x, g x * (markPrefix G (vP d x) t - markPrefix G (vP d x) s)) := by
  simp only [hw.markPrefix_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (HI.Link d))),
    Finset.sum_comm (s := (Finset.univ : Finset (HI.Site d))),
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p hp =>
    (hw.visible p hp).defect hD h₂ (hw.sources h p hp) g s t

theorem Witness.balance (hw : Witness Q I G) (h : On P Q G e ω) (hD : D.Good)
    (h₂ : 2 ≤ d) (hl : Q.len < J) : Balance Q e (charge Q ω I) (flow Q ω I h₂) := by
  intro g s t hs hst ht
  have hv := h.proxy_row h₂ hl g s t hs hst ht
  have hm := hw.defect h hD h₂ g s t
  simp only [charge,flow,add_sub_add_comm,mul_add,Finset.sum_add_distrib]
  linarith

theorem Witness.sample (hw : Witness Q I G) (h : On P Q G e ω) (hD : D.Good)
    (h₂ : 2 ≤ d) (hl : Q.len < J) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ J) :
    (∑ x, proxy Q J ω x t) + (∑ p ∈ I, ∑ x, extra p x t) = exterior Q e t := by
  have h₀ : ∀ x, charge Q ω I x (md J Q.t0) = 0 := by
    intro x
    have hm := md_pos (J := J) Q.t0
    have hx : ¬ (inS Q x ∧ inT Q J (md J Q.t0)) := fun ha => lower_out hl ha.2
    unfold charge proxy
    rw [if_neg hx,zero_add]
    exact Finset.sum_eq_zero fun p hp =>
      (hw.visible p hp).extra_off (hw.deep p hp) x _ hm.1 hm.2.le hx
  rw [Finset.sum_comm (s := I), ← Finset.sum_add_distrib]
  exact (hw.balance h hD h₂ hl).sample h₀ t ht ht'

/-- All tests and intervals share a single full-measure set. -/
theorem marked_balance (hD : D.Good) (Q : CbB d J) (e : ExB d J)
    (hw : Witness Q.1 I G) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q.1 G e,
      Balance Q.1 e (charge Q.1 γ.1 I) (flow Q.1 γ.1 I (cube_size Q)) := by
  filter_upwards [on_kernel P hw.inside e] with γ h
  exact hw.balance h hD (cube_size Q) (cb_len Q)

/-- The same sample as the empty kernel, at all times including the two
faces and the seam. No normalisation of either kernel is required. -/
theorem marked_sample (hD : D.Good) (Q : CbB d J) (e : ExB d J)
    (hw : Witness Q.1 I G) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q.1 G e, ∀ t : ℝ, 0 ≤ t → t ≤ J →
      (∑ x, proxy Q.1 J γ.1 x t) + (∑ p ∈ I, ∑ x, extra p x t) = exterior Q.1 e t := by
  filter_upwards [on_kernel P hw.inside e] with γ h
  exact hw.sample h hD (cube_size Q) (cb_len Q)

end FH.C86B
#print axioms FH.C86B.from_spn
#print axioms FH.C86B.from_spnC
#print axioms FH.C86B.Witness.inside
#print axioms FH.C86B.Witness.sources
#print axioms FH.C86B.Witness.markPrefix_sum
#print axioms FH.C86B.Witness.defect
#print axioms FH.C86B.Witness.balance
#print axioms FH.C86B.Witness.sample
#print axioms FH.C86B.marked_balance
#print axioms FH.C86B.marked_sample
