/-
**The field `cht`.** Charts exist about every support of diameter at most 9 R_k
between any two even tori with periods at least 200 R_(k+1).
-/
import FH.CT_Prim
import FH.CT_Show
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA FH.C FH.R6 FH.CN
open FHGR.U (Adm3)
variable {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K] {L : ℕ}

theorem chart (hD : D.Good) {A : Tile d J L} {B : Tile e K L} {X : Finset Cell} (hA : A.Standard X)
    (hB : B.Standard X) (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (κ g : ℝ) {R₁ R₂ : ℝ}
    (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J) (h' : 200*R₂ ≤ min (e:ℝ) K) :
    Chart R₁ R₂ d J e K (famC (FH.PB.F0B b ε P hor d J κ g)) (famC (FH.PB.F0B b ε P hor e K κ g)) X := by
  refine ⟨A.iso B P hor h₃ h h',_,Tile.family h₃ h h' hD,fun S => hA.contain,fun S => hB.contain,
    fun S s => ?_,fun hist mk => ⟨⟨Tile.exists_go hA hB,Tile.exists_go hB hA⟩,
      fun ω ω' H H' S hS => Tile.shown hA hB hS H H' mk⟩⟩
  refine (hA.hul_iff hB s).trans ?_
  exact iff_of_eq (congrArg (fun U => hul (d:=e) (J:=K) U = PA.img e K X)
    (congrArg (fun i => @Finset.image _ _ i (A.gate B).phi S) (Subsingleton.elim _ _)))

lemma Standard.of (hl : 16 ≤ L) (hs : 20 * L ≤ d) (ht : 20 * L ≤ J) {X : Finset Cell}
    (hX : FH.cdiam X+2 ≤ L) : (Tile.standard hl hs ht).Standard X := ⟨rfl,rfl,hX⟩

theorem cht [FHGR.U.Item3] (hD : D.Good) (b : SBas D) (cst : CstF) : ∃ t, ChT D b cst t := by
  refine ⟨fun _ => ⟨0,fun _ _ _ _ => 3000,1,one_pos⟩,?_⟩
  intro F hF _ q hq μ m g k _ _ d J e K _ _ _ _ hor _ _ _ _ hd hJ he hK X _ hX
  have r₀ : 3000 ≤ q.R₀ := hq.R.2
  have mo := fun (i j : ℕ) (h : i ≤ j) => FH.PB.Rj_mono hF (by linarith : 0 < q.R₀) j h
  have r0 : FHG.Rj F q 0 = q.R₀ := by unfold FHG.Rj; rw [pow_zero,mul_one]
  have rk : 3000 ≤ FHG.Rj F q k := by have := mo 0 k (Nat.zero_le _); rw [r0] at this; linarith
  have rn := mo k (k+1) (Nat.le_succ k)
  set L := ⌊9*FHG.Rj F q k⌋₊+16
  have lb : (L:ℝ) ≤ 9*FHG.Rj F q k+16 := by
    have := Nat.floor_le (by linarith : 0 ≤ 9*FHG.Rj F q k)
    simp only [L]; push_cast; linarith
  have hl : 16 ≤ L := by omega
  have sz : FH.cdiam X+2 ≤ L := by have := Nat.le_floor hX; omega
  have fit : ∀ {n : ℕ}, 200*FHG.Rj F q (k+1) ≤ n → 20*L ≤ n := by
    intro n hn
    have : (20*L:ℝ) ≤ n := by linarith
    exact_mod_cast this
  exact chart hD (Standard.of hl (fit hd) (fit hJ) sz) (Standard.of hl (fit he) (fit hK) sz) b _ _ hor _ g
    r₀ (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

#print axioms cht
end FH.CT
