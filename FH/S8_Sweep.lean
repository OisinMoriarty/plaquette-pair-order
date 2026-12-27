/-
FH.S8_Sweep. On any connected rectangle, use a neighbor toward
a fixed root as the helper for each site. With pins available,
at most five events per site suffice to match the target word.
-/
import FH.S8_Local
noncomputable section
namespace FH.S8
open FH FH.R7
variable {R : Finset Site} {w v : Word} {q : Site} {D : ℕ}

theorem final_letter (hq : q ∈ R) (hp : parity R w = parity R v)
    (he : ∀ x, x ≠ q → w x = v x) : Reach R 5 5 w v := by
  have e : (w q).par = (v q).par := by
    unfold parity at hp
    rw [← Finset.sum_erase_add _ _ hq, ← Finset.sum_erase_add _ (fun x => (v x).par) hq] at hp
    have u : ∑ x ∈ R.erase q, (w x).par = ∑ x ∈ R.erase q, (v x).par :=
      Finset.sum_congr rfl fun x hx => by rw [he x (Finset.mem_erase.mp hx).1]
    rw [u] at hp
    exact add_left_cancel hp
  have a : w q = v q ∨ (w q ≠ .s ∧ v q ≠ .s) := by
    cases u : w q <;> cases z : v q <;> rw [u,z] at e <;> first | decide | exact (by revert e;decide)
  rcases a with a|⟨b,c⟩
  · have same : w = v := funext fun x => if h : x = q then h.symm ▸ a else he x h
    rw [same]
    exact (Reach.refl _).mono (by decide) (by decide)
  · have eq : Function.update w q (v q) = v := by
      ext x
      by_cases u : x = q
      · rw [u,Function.update_self]
      · rw [Function.update_of_ne u,he x u]
    exact eq ▸ (pinTo hq b c).mono (by decide) (by decide)

def linked (S : Finset Site) (q : Site) :=
  ∀ x ∈ S, x ≠ q → ∃ y ∈ S, adj x y ∧ dst y q < dst x q

theorem sweep (v : Word) : ∀ n : ℕ, ∀ S : Finset Site, S.card ≤ n → S ⊆ R → q ∈ S →
    linked S q → ∀ w, parity R w = parity R v → (∀ x ∉ S, w x = v x) →
      Reach R (5*n) (5*n) w v
  | 0, S, hn, _, ht, _, _, _, _ => by have := Finset.card_pos.mpr ⟨q,ht⟩;omega
  | n+1, S, hn, hs, ht, l, w, hp, he => by
    by_cases u : (S.erase q).Nonempty
    swap
    · have f := final_letter (hs ht) hp fun x hx => he x fun h => u ⟨x, Finset.mem_erase.mpr ⟨hx,h⟩⟩
      exact f.mono (by omega) (by omega)
    obtain ⟨x,hx,m⟩ := Finset.exists_max_image _ (fun x => dst x q) u
    obtain ⟨ne,hS⟩ := Finset.mem_erase.mp hx
    obtain ⟨y,hy,a,_⟩ := l _ hS ne
    obtain ⟨t,r,e⟩ := prep hS hy a w (v x)
    have next : linked (S.erase x) q := by
      intro z hz hq
      have h := (Finset.mem_erase.mp hz).2
      obtain ⟨b,hb,hb',s⟩ := l z h hq
      have g := m z (Finset.mem_erase.mpr ⟨hq,h⟩)
      exact ⟨b,Finset.mem_erase.mpr ⟨fun eq => by subst b; exact not_lt.mpr g s,hb⟩,hb',s⟩
    have cont := sweep v n (S.erase x) (by rw [Finset.card_erase_of_mem hS];omega)
      ((Finset.erase_subset _ _).trans hs) (Finset.mem_erase.mpr ⟨ne.symm,ht⟩) next t
      ((enlarge r hs).par.trans hp) (fun z hz => by
        by_cases zx : z = x
        · rw [zx,e]
        have out : z ∉ S := fun h => hz (Finset.mem_erase.mpr ⟨zx,h⟩)
        exact (r.out out).trans (he z out))
    exact ((enlarge r hs).trans cont).mono (by omega) (by omega)

theorem finish (r : Rect R D) (hp : parity R w = parity R v)
    (he : ∀ x ∉ R, w x = v x) : Reach R (5*R.card) (5*R.card) w v := by
  have ne : R.Nonempty := by
    obtain ⟨a,b,m,n,hm,hn,_,rfl⟩ := r
    exact ⟨(a,b), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩⟩
  obtain ⟨q,hq⟩ := ne
  refine sweep v _ _ le_rfl (Finset.Subset.refl _) hq ?_ w hp he
  intro x hx h
  obtain ⟨y,hy,a,e⟩ := R7.next r hx hq h
  exact ⟨y,hy,a,by omega⟩

#print axioms finish
end FH.S8
