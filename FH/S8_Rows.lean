/-
FH.S8_Rows. One low box and a partition of the upper layer.
-/
import FH.S8_Slab
noncomputable section
namespace FH.S8
open FH FH.HX.Cu FH.QG
variable {ι : Type}

structure Sites (Q : Box) (B : ι → Box) : Prop where
  sub : ∀ i, (B i).sites ⊆ Q.sites
  cov : ∀ x ∈ Q.sites, ∃ i, x ∈ (B i).sites
  dis : ∀ i j x, x ∈ (B i).sites → x ∈ (B j).sites → i = j

structure Rows (Q D : Box) (B : ι → Box) : Prop where
  sites : Sites Q B
  low : D.sites = Q.sites
  fromQ : D.t0 = Q.t0
  early : D.t1 < Q.t1
  high : ∀ i, (B i).t0 = D.t1 ∧ (B i).t1 = Q.t1

variable {Q D U : Box} {B : ι → Box}

def pair {α : Type} (a : α) (b : ι → α) : Option ι → α
  | none => a
  | some i => b i

theorem ordered (Q : Box) : Q.t0 < Q.t1 := by unfold Box.t1;linarith [Q.hlen]

theorem Rows.range (h : Rows Q D B) : Q.t0 < D.t1 ∧ D.t1 < Q.t1 :=
  ⟨h.fromQ ▸ ordered D, h.early⟩

theorem rows_single (h1 : D.sites = Q.sites) (h2 : U.sites = Q.sites)
    (h3 : D.t0 = Q.t0) (h4 : U.t0 = D.t1) (h5 : U.t1 = Q.t1) :
    Rows Q D (fun _ : Unit => U) := by
  refine ⟨⟨fun _ => by show U.sites ⊆ Q.sites;rw [h2],fun x hx => ⟨(),by show x ∈ U.sites;rw [h2];exact hx⟩,fun i j _ _ _ => Subsingleton.elim _ _⟩,
    h1,h3,?_,fun _ => ⟨h4,h5⟩⟩
  rw [← h4,← h5];exact ordered U

variable [Fintype ι] [Nonempty ι]

theorem Sites.sum (h : Sites Q B) {A : Type} [AddCommMonoid A] (f : Site → A) :
    ∑ i, ∑ x ∈ (B i).sites,f x = ∑ x ∈ Q.sites, f x := by
  classical
  let g := fun x => if hx : x ∈ Q.sites then (h.cov x hx).choose else Classical.arbitrary ι
  have m : ∀ x ∈ Q.sites, x ∈ (B (g x)).sites := fun x hx => by
    unfold g;rw [dif_pos hx];exact (h.cov _ hx).choose_spec
  rw [← Finset.sum_fiberwise Q.sites g f]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  rw [Finset.mem_filter]
  constructor
  · intro hx
    have u := h.sub i hx
    exact ⟨u,h.dis _ _ _ (m x u) hx⟩
  · rintro ⟨hx,rfl⟩;exact m _ hx

theorem Sites.par (h : Sites Q B) (w : Word) :
    ∑ i, parity (B i).sites w = parity Q.sites w :=
  h.sum (fun x => (w x).par)

theorem vol_box (Q : Box) : Q.vol = Q.sites.card * (Q.t1 - Q.t0) := by
  simp [Box.vol,Box.sites,Box.t1]

theorem Rows.two (h : Rows Q D B) : Two Finset.univ (pair D B) Q D.t1 := by
  obtain ⟨p,q⟩ := h.range
  refine ⟨⟨?_,?_,?_,?_,Set.finite_singleton _⟩,h.range,?_⟩
  · rintro (_|i) _
    · exact ⟨by rw [pair,h.low],h.fromQ.ge,q.le⟩
    · exact ⟨h.sites.sub i,p.le.trans (h.high i).1.ge,(h.high i).2.le⟩
  · intro x hx t t0 t1 ne
    have nt : t ≠ D.t1 := ne
    rcases lt_or_gt_of_ne nt with lt|gt
    · exact ⟨none,Finset.mem_univ _,by rw [pair,h.low];exact hx,h.fromQ.trans_lt t0,lt⟩
    · obtain ⟨i,hi⟩ := h.sites.cov x hx
      exact ⟨some i,Finset.mem_univ _,hi,(h.high i).1.trans_lt gt,(h.high i).2.symm ▸ t1⟩
  · rintro (_|i) _ (_|j) _ x t hx ht hy hu
    · rfl
    · exact (not_lt_of_ge (h.high j).1.ge (hu.1.trans ht.2)).elim
    · exact (not_lt_of_ge (h.high i).1.ge (ht.1.trans hu.2)).elim
    · exact congrArg some (h.sites.dis i j x hx hy)
  · have card : ∑ i, ((B i).sites.card:ℝ) = Q.sites.card := by simpa using h.sites.sum (fun _ => (1:ℝ))
    rw [Fintype.sum_option]
    simp only [pair,vol_box,h.low,h.fromQ,fun i => (h.high i).1,fun i => (h.high i).2,
      ← Finset.sum_mul,card]
    ring
  · rintro (_|i) _
    · exact Or.inl ⟨h.fromQ,rfl⟩
    · exact Or.inr (h.high i)

#print axioms Rows.two
end FH.S8
