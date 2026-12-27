/-
A primitive in a trial box has no vertex or failed stretch in the slab of the lower time face.
-/
import FH.CY_TLift
import FH.PH_Th
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
local notation "𝐘" => Ysy b ε hor d
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

omit [NeZero J] in
theorem in_slab (h : 0 ≤ t) (h' : t < J) :
    ∃ j : Fin J, t ∈ slabS 1 j := by
  refine ⟨⟨⌊t⌋₊,Nat.floor_lt h |>.mpr h'⟩,?_⟩
  simpa only [slabS,Set.mem_Ico,mul_one] using And.intro (Nat.floor_le h) (Nat.lt_floor_add_one t)

theorem base_out (h : Q.len < J) : ¬ inT Q J (md J Q.t0) := by
  intro ht
  obtain ⟨k,a,b⟩ := (inT_ex Q _).mp ht
  obtain ⟨l,u⟩ := md_ex (J:=J) Q.t0
  have j0 : (0:ℝ) < J := dpos
  have k0 : (0:ℝ) < (J:ℝ)*((k+l:ℤ):ℝ) := by push_cast;linarith
  have k1 : (1:ℝ) ≤ ((k+l:ℤ):ℝ) := by
    have p := pos_of_mul_pos_right k0 j0.le
    exact_mod_cast (show 1 ≤ k+l from Int.add_one_le_of_lt (by exact_mod_cast p))
  have z := le_mul_of_one_le_right j0.le k1
  push_cast at z
  change md J Q.t0 + J*k < Q.t0+Q.len at b
  linarith

def Enters (Q : Box) (Z : Finset (Sl d × Fin J)) :=
  ∀ z ∈ SZr d J Z, 0 < dep Q z

theorem Enters.slab (p : Enters Q Z) (h : (x,j) ∈ Z) (ht : t ∈ slabS 1 j) :
    inS Q x ∧ inT Q J t := by
  have e := p ((x,j),none) (by simp [SZr,h])
  simp only [dep,rlc,pos,reduceCtorEq,if_false,add_zero] at e
  obtain ⟨a,k⟩ := lt_min_iff.mp (sub_pos.mp e)
  obtain ⟨b,c⟩ := lt_min_iff.mp k
  refine ⟨⟨by linarith only [a],by linarith only [b]⟩,?_⟩
  let z := ((j:ℕ):ℝ)+1/2
  have r := cdf_tri (p:=J) dpos (z - (Q.t0+Q.len/2)) (t-z)
  rw [show z - (Q.t0+Q.len/2)+(t-z) = t - (Q.t0+Q.len/2) by ring] at r
  simp only [slabS,Set.mem_Ico,mul_one] at ht
  have l : |t-z| ≤ 1/2 := abs_le.mpr (by dsimp [z]; constructor <;> linarith)
  have y := (cdf_le (p:=J) dpos _).trans l
  unfold inT
  dsimp [z] at r y
  linarith

theorem vertex (p : Enters Q Z) (f : cfg b ε hor d J Z u) (i : Fin u.1.1) :
    inT Q J (u.2 i) ∧ ((Ysy b ε hor d).X (u.1.2.1 i).1) ⊆ bs Q d := by
  have ht : 0 < u.2 i ∧ u.2 i < J := f.2.1.1 i
  obtain ⟨j,hj⟩ := in_slab (J:=J) ht.1.le ht.2
  have g : ∀ x ∈ (Ysy b ε hor d).X (u.1.2.1 i).1, inS Q x ∧ inT Q J (u.2 i) := by
    intro x hx
    have m : (x,j) ∈ foot 1 J u := by
      unfold foot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨i,hx,hj⟩⟩
    exact Enters.slab p (f.2.2 m) hj
  have hne : ((Ysy b ε hor d).X (u.1.2.1 i).1).Nonempty :=
    (FH.PC.X_facts (D:=D₀) (s:=tor d) (u.1.2.1 i).1).1
  obtain ⟨a,ha⟩ := hne
  exact ⟨(g a ha).2,fun x hx => mem_bs.mpr (g x hx).1⟩

#print axioms vertex
end FH.CY
