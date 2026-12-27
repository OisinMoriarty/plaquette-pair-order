/-
A lower face outside the marked footprint sees the empty failed state, even at a time seam.
-/
import FH.CY_TSlab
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
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

theorem idle (p : Enters Q Z) (f : cfg b ε hor d J Z u)
    (h0 : 0 ≤ t) (h1 : t < J) (e : ¬inT Q J t) :
    ∀ x, stt u t x = none := by
  obtain ⟨j,hj⟩ := in_slab h0 h1
  have k : ∀ x, (x,j) ∉ Z := fun x hx => e (p.slab hx hj).2
  have z : ∀ x, volume (Fset 1 u x j) = 0 := by
    intro x
    by_contra c
    exact k x (f.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (pos_iff_ne_zero.mpr c)⟩))
  have r : ∀ i, u.2 i ∉ slabS 1 j := by
    intro i a
    obtain ⟨x,hx⟩ := (FH.PC.X_facts (D:=D₀) (s:=tor d) (u.1.2.1 i).1).1
    exact k x (f.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨i,hx,a⟩⟩))
  intro x
  obtain ⟨s,hs,hs'⟩ : ∃ s ∈ slabS 1 j, stt u s x = none := by
    by_contra c
    push_neg at c
    have h : slabS 1 j ⊆ Fset 1 u x j := fun _ a => ⟨a,c _ a⟩
    have g := measure_mono (μ:=volume) h
    rw [z] at g
    simp [slabS,Real.volume_Ico] at g
  have a : Nt u.2 s = Nt u.2 t := by
    unfold Nt
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    have q := r i
    simp only [slabS,Set.mem_Ico,mul_one] at hs hj q
    constructor
    · exact fun l => le_of_not_gt fun v => q ⟨hj.1.trans v.le,l.trans_lt hs.2⟩
    exact fun l => le_of_not_gt fun v => q ⟨hs.1.trans v.le,l.trans_lt hj.2⟩
  unfold stt at hs' ⊢
  rwa [←a]

def Entries (b : SBas D₀) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
    (u : (Ysy b ε hor d).Ω) :=
  ∀ i, sit b (tor d) ((u.1.2.1 i).1.mat D₀ ε hor) (u.1.2.1 i).2.2 (u.1.2.1 i).2.1 ≠ 0

theorem no_spin (hD : D₀.Good) (l : Q.len < J) (p : Enters Q Z)
    (f : cfg b ε hor d J Z u) (w : Entries b ε hor d u) (s : ℝ) :
    FH.PH.spS' b d (stt u s) = 0 := by
  have e := md_pos (J:=J) Q.t0
  have n := idle p f e.1 e.2 (base_out l)
  have a := FH.PH.sp_const b ε hor d hD f.1 w
  have r : FH.PH.spS' b d (stt u (md J Q.t0)) = 0 := by
    unfold FH.PH.spS'
    exact Finset.sum_eq_zero fun x _ => by rw [n x];rfl
  exact (a (Nt u.2 s)).trans ((a (Nt u.2 (md J Q.t0))).symm.trans r)

#print axioms no_spin
end FH.CY
