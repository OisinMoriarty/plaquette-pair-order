/-
A legal seam closure with linear cost on every finite rooted grid. Rearrange from the outermost sites to the root, preserving parity.
-/
import FH.RS16_Pair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

def height (x : Site) : ℕ := x.1.toNat + x.2.toNat
def rooted (R : Finset Site) : Prop :=
  0 ∈ R ∧ ∀ x ∈ R, x ≠ 0 → ∃ y ∈ R, adj x y ∧ height y < height x

theorem single (hx : x ∈ R) (hp : (w x).par = (v x).par)
    (ho : ∀ y, y ≠ x → w y = v y) : Reach R 5 5 w v := by
  have s : w x = .s ↔ v x = .s := by
    generalize w x = l at hp ⊢
    generalize v x = l' at hp ⊢
    cases l <;> cases l' <;> simp_all [Letter.par]
  by_cases b : w x = .s
  · have e : w = v := funext (fun y => if h : y = x then h ▸ b.trans (s.mp b).symm else ho y h)
    rw [e]
    exact (Reach.refl _).mono (by decide) (by decide)
  have r := pinTo hx b (mt s.mpr b)
  have e : Function.update w x (v x) = v := by
    funext y
    by_cases k : y = x
    · rw [k,Function.update_self]
    rw [Function.update_of_ne k,ho y k]
  rw [e] at r
  exact r.mono (by decide) (by decide)

theorem sweep (n : ℕ) (h : rooted R) (hc : R.card ≤ n)
    (hp : parity R w = parity R v) (ho : ∀ z ∉ R, w z = v z) :
    Reach R (5*n) (5*n) w v := by
  induction n generalizing R w with
  | zero =>
    have := Finset.card_pos.mpr (show R.Nonempty from ⟨0,h.1⟩)
    omega
  | succ n ih =>
    obtain ⟨x,hx,m⟩ := Finset.exists_max_image R height ⟨0,h.1⟩
    by_cases ez : x = 0
    · have eq : R = {0} := by
        refine Finset.ext (fun z => ⟨fun hz => Finset.mem_singleton.mpr ?_,?_⟩)
        · by_contra e
          obtain ⟨y,_,_,hy⟩ := h.2 z hz e
          have lt := hy.trans_le (m _ hz)
          rw [ez] at lt
          exact Nat.not_lt_zero _ lt
        · intro hz;rw [Finset.mem_singleton.mp hz];exact h.1
      rw [eq] at hp ho
      simp only [parity,Finset.sum_singleton] at hp
      exact (single h.1 hp (fun z hz => ho z (by simpa using hz))).mono (by omega) (by omega)
    obtain ⟨y,hy,a,_⟩ := h.2 x hx ez
    obtain ⟨i,r⟩ := put hx hy a w (v x)
    have nx : x ≠ y := adj_ne a
    let u := set2 w x (v x) y i
    have ux : u x = v x := by unfold u;rw [set2,Function.update_of_ne nx,Function.update_self]
    have hs : rooted (R.erase x) := by
      refine ⟨Finset.mem_erase.mpr ⟨Ne.symm ez,h.1⟩,?_⟩
      intro z hz nz
      obtain ⟨z',hz',a',lo⟩ := h.2 z (Finset.mem_erase.mp hz).2 nz
      refine ⟨z',Finset.mem_erase.mpr ⟨?_,hz'⟩,a',lo⟩
      exact ne_of_lt (lo.trans_le (m _ (Finset.mem_erase.mp hz).2)) |>.imp (fun he => congrArg height he)
    have he : parity (R.erase x) u = parity (R.erase x) v := by
      have k : parity R u = parity R v := r.par.trans hp
      unfold parity at k ⊢
      rw [← Finset.add_sum_erase _ _ hx,← Finset.add_sum_erase _ (fun z => (v z).par) hx,ux] at k
      exact add_left_cancel k
    have he' : ∀ z ∉ R.erase x, u z = v z := by
      intro z hz
      by_cases hzx : z = x
      · rw [hzx,ux]
      have a' : z ∉ R := fun hm => hz (Finset.mem_erase.mpr ⟨hzx,hm⟩)
      exact (r.out a').trans (ho z a')
    have t := ih hs (by rw [Finset.card_erase_of_mem hx];omega) he he'
    exact (r.trans (reach_more (Finset.erase_subset _ _) t)).mono (by omega) (by omega)
#print axioms sweep
end FH.RS16
