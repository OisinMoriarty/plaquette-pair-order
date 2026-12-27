/-
Interior cells and the surface cost of all other cells of the fundamental domain.
-/
import FH.RS16_Local
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : MPot} {ε₀ : ℝ} {H H' : History}

def deep (Q : Box) : Finset Cell := Q.sites ×ˢ Finset.Ico (1:ℤ) Q.L1

theorem Frame.inside (f : Frame Q d) (hx : Q.inside X) :
    (tbox d d).inside X := by
  have h0 : 0 < d := lt_of_lt_of_le (by decide) f.hd
  have h1 : (tbox d d).t1 = d := by simp [tbox, Box.t1,h0]
  intro z hz
  obtain ⟨a,b⟩ := hx z hz
  refine ⟨f.sub a,fun t ht => ?_⟩
  obtain ⟨u,v⟩ := b ht
  rw [f.t] at u
  exact ⟨show 0 ≤ t by linarith,show t ≤ _ by rw [h1];linarith [f.hi]⟩

theorem Frame.strictDeep (f : Frame Q d) (hx : X ⊆ deep Q) : Str Q X := by
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_product.mp (hx hz)
  obtain ⟨b,c⟩ := Finset.mem_Ico.mp b
  have m : 1 ≤ (z.2:ℝ) := by exact_mod_cast b
  have n : (z.2:ℝ)+1 ≤ Q.L1 := by exact_mod_cast (show z.2+1 ≤ Q.L1 by omega)
  refine ⟨a,fun t ht => ?_⟩
  obtain ⟨ht,ht'⟩ := ht
  rw [Box.t1,f.t,f.cube]
  constructor <;> linarith

theorem t_inside (hd : 2 ≤ d) (hx : (tbox d d).inside X) : X ⊆ tcells d d := by
  have ht : (tbox d d).t1 = d := by simp [tbox, Box.t1,show 0 < d by omega]
  intro z hz
  obtain ⟨a,b,c⟩ := ins_cm hx hz
  change (0:ℝ) < z.2+1 at b
  rw [ht] at c
  have k : (0:ℤ) < z.2+1 := by exact_mod_cast b
  exact Finset.mem_product.mpr ⟨a,Finset.mem_Ico.mpr ⟨by omega,by exact_mod_cast c⟩⟩

theorem Frame.deep_sub (f : Frame Q d) : deep Q ⊆ tcells d d :=
  t_inside f.hd (f.inside (f.strictDeep (Finset.Subset.refl _)).inside)

theorem Frame.shadow (f : Frame Q d) (hx : (tbox d d).inside X)
    (off : ¬∃ z ∈ tcells d d \ deep Q, z ∈ X) : Str Q X := by
  refine f.strictDeep fun z hz => by_contra fun hn => ?_
  exact off ⟨z,Finset.mem_sdiff.mpr ⟨t_inside f.hd hx hz,hn⟩,hz⟩

theorem Frame.surface (f : Frame Q d) : ((tcells d d \ deep Q).card:ℝ) ≤ 1537 * (d:ℝ)^2 := by
  have h : 0 < Q.L1 := by
    have u : 0 < (Q.L1:ℝ) := f.cube ▸ Q.hlen
    exact_mod_cast u
  rw [Finset.card_sdiff_of_subset f.deep_sub,Nat.cast_sub (Finset.card_le_card f.deep_sub)]
  have th : (tcells d d).card = d^2*d := by
    rw [tcells,Finset.card_product,grid_card,Int.card_Ico];simp
  have s : Q.sites.card = Q.L1^2 := by
    rw [Box.sites,Finset.card_product,Int.card_Ico,Int.card_Ico,← f.square];simp [sq]
  have dh : (deep Q).card = Q.L1^2*(Q.L1-1) := by
    rw [deep,Finset.card_product,s,Int.card_Ico];congr 1;omega
  rw [th,dh,f.width]
  push_cast [Nat.cast_sub h]
  nlinarith [sq_nonneg (Q.L1:ℝ)]

#print axioms Frame.surface
end FH.RS16
