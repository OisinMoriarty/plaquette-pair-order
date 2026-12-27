/-
The new family and the iteration, rate 0 bounds on S₀ only.
-/
import FH.Clip_Two_Labels
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CYK
open FH.CY FH.C Classical FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}
variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n} {S₀ : M.Hist → Prop}

variable {u : Pass D S₀ g δ B R c₀ ε W j y U V F F'} {θ : L.Θ} {θ' : L'.Θ}

theorem tight (hs : ∀ {X ω G}, D.good X ω G → S₀ ω) (r : Pair D δ y strict L L') (b : ∀ᵐ θ ∂L.π₀, Bounded L y θ)
    (b' : ∀ᵐ θ ∂L'.π₀, Bounded₀ S₀ L' y θ) :
    ∃ (r : L.Θ₀ → L'.Θ₀ → Prop) (e : L.nF ≃ L'.nF), TrC L.π₀ L'.π₀ r ∧ Shape (L:=L) (L':=L') e ∧
    ∀ θ θ', r θ θ' → L.marks θ = L'.marks θ' ∧ ∀ s s', Flags (L:=L) (L':=L') e s s' →
      ∀ ω G, D.good L.S ω G → (strict = true → Only (M:=M) L.S G (L.marks θ)) →
        ‖L.f ω G θ s y‖ ≤ L.A ∧ ‖L'.f ω G θ' s' y‖ ≤ L.A ∧
        ‖L.f ω G θ s y - L'.f ω G θ' s' y‖ ≤ L.A * (L.m * δ) := by
  obtain ⟨a,e,l,k,f⟩ := r.law
  refine ⟨_,e,law_trim l b b',k,fun θ θ' h => ⟨(f _ _ h.1).1,?_⟩⟩
  intro s s' v ω G p t
  exact ⟨h.2.1 _ (v.slots (L:=L) (L':=L')) ω G,(h.2.2 _ (Flags.right k v) ω G (hs p)).trans_eq r.A.symm,
    (f _ _ h.1).2 s s' v ω G p t⟩

variable (u) in
abbrev Pass.left (p : Particle F W) := p.asLabel U F R W c₀

variable (u) in
abbrev Pass.right (p : Particle F W) := (u.fam.part W p).asLabel V F' R W c₀

variable (u)
include u

theorem Pass.paired (p : Particle F W) :
    Pair D (fee B δ 16) y p.tru (p.asLabel U F R W c₀) (u.right p) := by
  rcases p with a|a
  · exact (u.fam.lab a).grow (u.frame.grow _)
  exact (u.eligible a.1 a.2).dummyPair a (u.fam.el W a) rfl rfl

theorem Pass.both (p : Particle F W) :
    (∀ᵐ θ ∂(p.asLabel U F R W c₀).π₀, Bounded (p.asLabel U F R W c₀) y θ) ∧
    (∀ᵐ θ ∂(u.right p).π₀, Bounded₀ S₀ (u.right p) y θ) := by
  rcases p with a|a
  · exact ⟨(u.side.lab a).norm,(u.ref.lab _).norm⟩
  have h := u.eligible a.1 a.2
  exact ⟨ae_of_all _ fun _ _ _ ω G => by
    change ‖-GA U (F.lab _) R y ω G‖ ≤ _
    rw [norm_neg];exact h.act.ga _ _,
    ae_of_all _ fun _ _ _ ω G hK => by
    change ‖-GA V (F'.lab _) R y ω G‖ ≤ _
    rw [norm_neg];exact h.act'.ga _ _ hK⟩

theorem Pass.arm (p : Particle F W) : (p.asLabel U F R W c₀).S ⊆ tS R W p.lab := by
  rcases p with a|a
  · change (F.lab a).S ⊆ tS R W (F.lab a)
    unfold tS
    split
    next e => exact (u.eligible a e).in32
    exact Finset.Subset.refl _
  change M.B (F.lab a.val).anchor (32*R) ⊆ tS R W (F.lab a.val)
  rw [tS,if_pos a.2]

theorem Pass.narrow (p : Particle F W) (t : p.tru = true) :
    (p.asLabel U F R W c₀).S = p.lab.S ∧
      ∀ θ, ∀ z ∈ (p.asLabel U F R W c₀).marks θ, M.mcell z ∈ p.lab.S := by
  rcases p with a|a
  · exact ⟨rfl,(u.side.lab a).inside⟩
  contradiction

theorem Pass.mark (p : Particle F W) (θ : (p.asLabel U F R W c₀).Θ₀) (z : M.Mk)
    (hz : z ∈ (p.asLabel U F R W c₀).marks θ) : p.tru = true ∧ M.mcell z ∈ p.lab.S := by
  rcases p with a|a
  · exact ⟨rfl,(u.side.lab a).inside θ z hz⟩
  exact (Finset.notMem_empty z hz).elim

theorem Pass.branch (p : Fin n → Particle F W)
    (h : ∀ i j, i ≠ j → (p i).tru = true → (p j).tru = true → Disjoint (p i).lab.S (p j).lab.S)
    (θ : ∀ i, ((p i).asLabel U F R W c₀).Θ₀)
    (k : Only (M:=M) (Finset.univ.biUnion fun i => tS R W (p i).lab) G
      (Finset.univ.biUnion fun i => ((p i).asLabel U F R W c₀).marks (θ i)))
    (i : Fin n) (t : (p i).tru = true) :
    Only (M:=M) ((p i).asLabel U F R W c₀).S G (((p i).asLabel U F R W c₀).marks (θ i)) := by
  have sub := (u.arm (p i)).trans (Finset.subset_biUnion_of_mem
    (fun i => tS R W (p i).lab) (Finset.mem_univ i))
  unfold Only at k ⊢
  ext z
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨l,_,e⟩ := Finset.mem_biUnion.mp (k ▸ Finset.mem_filter.mpr ⟨a,sub b⟩)
    rcases eq_or_ne i l with rfl|r
    · exact e
    obtain ⟨v,s⟩ := u.mark (p l) (θ l) _ e
    rw [(u.narrow _ t).1] at b
    exact (Finset.disjoint_left.mp (h _ _ r t v) b s).elim
  intro e
  refine ⟨?_,by rw [(u.narrow _ t).1];exact (u.narrow _ t).2 _ _ e⟩
  have h0 : z ∈ Finset.univ.biUnion (fun i => ((p i).asLabel U F R W c₀).marks (θ i)) :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,e⟩
  rw [←k] at h0
  exact (Finset.mem_filter.mp h0).1

set_option maxHeartbeats 1100000 in
theorem Pass.cluster (c : CIx F R W) :
    Pair D (fee B δ 16) y true (C.cluster U F R W c₀ c)
      (C.cluster V F' R W c₀ (u.fam.idx R W c)) := by
  obtain ⟨⟨n,p⟩,_,_,hdj⟩ := c
  let P := fun i => (p i).asLabel U F R W c₀
  let P' := fun i => u.right (p i)
  have l := fun i => u.paired (p i)
  choose r k h1 h2 h3 using fun i => tight u.clean (l i) (u.both _).1 (u.both _).2
  have S : (Finset.univ.biUnion fun i => tS R W (p i).lab) =
      Finset.univ.biUnion (fun i => tS R W (u.fam.part W (p i)).lab) :=
    Finset.biUnion_congr rfl fun i _ => (u.fam.part_label (p i)).1.tS
  have m : (∑ i, (P i).m) = ∑ i, (P' i).m := Finset.sum_congr rfl fun i _ => (l i).m
  have A : (n.factorial:ℝ)⁻¹ * ∏ i, (P i).A = (n.factorial:ℝ)⁻¹ * ∏ i, (P' i).A :=
    congrArg ((n.factorial:ℝ)⁻¹ * ·) (Finset.prod_congr rfl fun i _ => (l i).A)
  have A0 : 0 ≤ (n.factorial:ℝ)⁻¹ * ∏ i, (P i).A :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (l i).A0)
  refine ⟨S,m,A,A0,_,Equiv.sigmaCongrRight k,TrC.pi h1,?_,?_⟩
  · exact ⟨fun ⟨i,k⟩ => (h2 i).x k,fun ⟨i,k⟩ => (h2 i).r k,fun ⟨i,k⟩ => (h2 i).n k⟩
  intro θ θ' v
  refine ⟨?_,?_⟩
  · change (Finset.univ.biUnion fun i => (P i).marks (θ i)) =
      (Finset.univ.biUnion fun i => (P' i).marks (θ' i))
    exact Finset.biUnion_congr rfl fun i _ => (h3 i _ _ (v i)).1
  intro s s' z ω G d a
  have sub : ∀ i, (P i).S ⊆ Finset.univ.biUnion fun i => tS R W (p i).lab := fun i =>
    (u.arm (p i)).trans (Finset.subset_biUnion_of_mem (fun i => tS R W (p i).lab) (Finset.mem_univ i))
  have q := fun i => (h3 i _ _ (v i)).2 (fun k => s ⟨i,k⟩) (fun k => s' ⟨i,k⟩)
    (fun k => z ⟨i,k⟩) ω G (D.sub (sub i) d) (u.branch p hdj θ (a rfl) i)
  exact change_factorial (m:=fun i => (P i).m) (A:=fun i => (P i).A)
    (f:=fun i => (P i).f ω G (θ i) (fun k => s ⟨i,k⟩) y)
    (h:=fun i => (P' i).f ω G (θ' i) (fun k => s' ⟨i,k⟩) y)
    (fun i => (q i).1) (fun i => (q i).2.1) (fun i => (q i).2.2)

set_option maxHeartbeats 800000 in
def Pass.newFamily : PairF D (fee B δ 16) y (newFam U F R W j c₀ ε) (newFam V F' R W j c₀ ε) where
  e := u.fam.newIndex R W j c₀ ε U V
  lab := by
    rintro (c|a|⟨k,l⟩)
    · exact u.cluster c
    · exact (u.fam.lab a.1).grow (u.frame.grow _)
    have p := u.eligible l.1 l.2
    fin_cases k
    · exact p.failed
    · exact p.trueResidual
    exact p.dummyResidual

omit u in
def Ready₀ (S₀ : M.Hist → Prop) (D : Domain M) (c : Cst) (R₀ : ℝ) (B : ℝ) (y : Fld) (F : Fam M g) (j : ℕ) :=
  Side₀ S₀ D B (c.Rj R₀ j) c.c₀ (c.eps R₀ j) (2^j) j y (stage c R₀ F j).1 (stage c R₀ F j).2

omit u in
theorem paired_step {c : Cst} {R₀ : ℝ}
    (h : StagePair D c R₀ y F F' j δ) (v : Frame D g δ B (c.Rj R₀ j) (c.eps R₀ j) y)
    (s : Ready D c R₀ B y F j) (s' : Ready₀ S₀ D c R₀ B y F' j)
    (sub : ∀ {X ω G}, D.good X ω G → S₀ ω)
    (stay : ∀ {a Q ω}, TC M a (c.Rj R₀ j) Q → S₀ ω → ∀ G A, ∀ᵐ z ∂M.ker 0 Q A (M.ext Q ω G), S₀ z) :
    StagePair D c R₀ y F F' (j+1) (fee B δ 16) := by
  obtain ⟨⟨p⟩,⟨f⟩⟩ := h
  let r := Pass.mk v s s' sub stay p f
  exact ⟨⟨r.newPotential⟩,⟨r.newFamily⟩⟩

omit u in
theorem iteration {c : Cst} {R₀ : ℝ} (g0 : 0 ≤ g) (h : PairF D g y F F')
    (fr : ∀ i < n, Frame D g g B (c.Rj R₀ i) (c.eps R₀ i) y)
    (s : ∀ i < n, Ready D c R₀ B y F i) (t : ∀ i < n, Ready₀ S₀ D c R₀ B y F' i)
    (sub : ∀ {X ω G}, D.good X ω G → S₀ ω)
    (stay : ∀ i < n, ∀ {a Q ω}, TC M a (c.Rj R₀ i) Q → S₀ ω → ∀ G A,
      ∀ᵐ z ∂M.ker 0 Q A (M.ext Q ω G), S₀ z) :
    StagePair D c R₀ y F F' n (fee B g (16*n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,fee_zero]
    exact ⟨⟨PairP.zero D g0 y⟩,⟨h⟩⟩
  | succ n ih =>
    have v := fr n n.lt_succ_self
    have prev := ih (fun i h => fr i (Nat.lt_succ_of_lt h)) (fun i h => s i (Nat.lt_succ_of_lt h))
      (fun i h => t i (Nat.lt_succ_of_lt h))
      (fun i h => stay i (Nat.lt_succ_of_lt h))
    have eq : fee B g (16*(n+1)) = fee B (fee B g (16*n)) 16 := by
      unfold fee;rw [Nat.mul_add,Nat.mul_one,pow_add,mul_assoc]
    rw [eq]
    exact paired_step prev { v with pay := v.grow _ } (s n n.lt_succ_self) (t n n.lt_succ_self)
      sub (stay n n.lt_succ_self)

end FH.CYK
