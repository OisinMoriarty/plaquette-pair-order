/-
TT: the stage sums over the fibre of a support, at the actual place and at the standard place.
Two transports of stages: over the identity for weakly agreeing histories (near) and over the
translation (iso). No estimate, no retained history and no local condition occurs.
-/
import FH.TT_Trial
import FH.TT_Carry
import FH.TT_Near
import FH.TT_Prim
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.C FH.CN
open FH.RiskH.Edge (ag Look)
open FH.RiskH.Clip (LookAt)
open FH.SY (z0 hul_near)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-! ### hulls -/
theorem hul_rc (w : Site) (c : Fin (J+1)) (S : Finset (RC d J)) (T : Finset (Pl d × Fin J)) :
    hul (d:=d) (J:=J) (S.image (rc w c)) = T.image (base w c) ↔ hul S = T := by
  classical
  have mem : ∀ y o, ((base w c y,o) : RC d J) ∈ S.image (rc w c) ↔ (y,o) ∈ S := by
    intro y o
    rw [← rc_apply w c (y,o)]
    exact (rc w c).injective.mem_finset_image
  have H : ∀ y, base w c y ∈ hul (d:=d) (J:=J) (S.image (rc w c)) ↔ y ∈ hul S := by
    intro y
    unfold hul
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine or_congr (mem y none) (exists_congr fun k => or_congr (mem y _) ?_)
    constructor
    · rintro ⟨z,e,m⟩
      obtain ⟨z,rfl⟩ := (base w c).surjective z
      rw [nxt_base] at e
      exact ⟨z,(base w c).injective e,(mem z _).1 m⟩
    · rintro ⟨z,rfl,m⟩
      exact ⟨base w c z,nxt_base w c z k,(mem z _).2 m⟩
  have K : ∀ y, base w c y ∈ T.image (base w c) ↔ y ∈ T := fun y => (base w c).injective.mem_finset_image
  constructor
  · intro e
    ext y
    rw [← H,e,K]
  · intro e
    ext z
    obtain ⟨y,rfl⟩ := (base w c).surjective z
    rw [H,K,e]

theorem proj_shift (X : Finset Cell) (a : Site) (j : ℤ) :
    projection d J (shiftCells a j X) = (projection d J X).image (base a (cutOf J j)) := by
  classical
  unfold projection shiftCells
  rw [Finset.image_image,Finset.image_image]
  refine Finset.image_congr fun z _ => ?_
  change (tp d (z.1+a),PA.tj J (z.2+j)) = (mv a (tp d z.1),advance _ (PA.tj J z.2))
  rw [mv_tp,cut_tj]

open Classical in
/-- every refined support with the hull of X lies in one ball -/
theorem ball_of {X : Finset Cell} {z₀ : Cell} (h₀ : z₀ ∈ X) {S : Finset (RC d J)}
    (h : hul (d:=d) (J:=J) S = projection d J X) :
    S ⊆ Bl (d:=d) (J:=J) (pos (z0 (reduceCell d J z₀))) (cdiam X) := by
  intro s hs
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
  have m : s.1 ∈ hul (d:=d) (J:=J) S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
    obtain ⟨y,_|k⟩ := s
    · exact .inl hs
    · exact .inr ⟨k,.inl hs⟩
  rw [h] at m
  obtain ⟨z,hz,e⟩ := Finset.mem_image.1 m
  obtain ⟨c1,c2,c3⟩ := crd hz h₀
  have dp : (0:ℝ) < d := dpos
  have jp : (0:ℝ) < J := dpos
  have near : dP d J (pos s) (pos (z0 s.1)) ≤ 1/2 := by
    obtain ⟨y,_|k⟩ := s
    · rw [dP_self]; norm_num
    · have q : ∀ (n : ℕ) [NeZero n] (a b : ℝ), |a-b| ≤ 1/2 → |cdf n (a-b)| ≤ 1/2 := fun n _ a b h =>
        (cdf_le dpos _).trans h
      unfold dP
      refine max_le (q d _ _ ?_) (max_le (q d _ _ ?_) (q J _ _ ?_)) <;>
        (fin_cases k <;> simp [pos,z0] <;> norm_num)
  have far : dP d J (pos (z0 s.1)) (pos (z0 (reduceCell d J z₀))) ≤ cdiam X := by
    rw [← e]
    have q (p : ℕ) [NeZero p] (u v : ℤ) (hu : |u-v| ≤ cdiam X) :
        |cdf p ((((u % p).toNat : ℕ):ℝ) - (((v % p).toNat : ℕ):ℝ))| ≤ cdiam X := by
      rw [cdf_period]
      exact (cdf_le dpos _).trans (by exact_mod_cast hu)
    unfold dP
    refine max_le ?_ (max_le ?_ ?_)
    · simpa [pos,z0,reduceCell,tp] using q d _ _ c1
    · simpa [pos,z0,reduceCell,tp] using q d _ _ c2
    · simpa [pos,z0,reduceCell,PA.tj] using q J _ _ c3
  linarith [dP_tri (d:=d) (J:=J) (pos s) (pos (z0 s.1)) (pos (z0 (reduceCell d J z₀)))]

/-! ### the three comparisons -/
section core
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {κ g R₁ R₂ R₀ : ℝ} {C : Cst} {k : ℕ}

set_option quotPrecheck false in
local notation "𝐔" => (stage C R₀ (famC (F0B b ε P hor d J κ g)) k).1

theorem near_sum (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J)
    (hR : ∀ i < k, R₁ ≤ C.Rj R₀ i ∧ C.Rj R₀ i ≤ R₂ ∧ 0 ≤ C.Rj R₀ i)
    (hv : ∀ i < k, SInv (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).1
      (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).2 (C.Rj R₀ i) (2^i))
    (Y : FH.C.Fld) (T : Finset (Pl d × Fin J)) {ω ω' : HB d J}
    (H : ∀ S : Finset (RC d J), hul S = T → ag S ω ω') :
    classValue 𝐔 ω ∅ Y T = classValue 𝐔 ω' ∅ Y T := by
  classical
  obtain ⟨ru,-,hU,-⟩ := stage_iso (near (d:=d) (J:=J) P hor (g:=g) h₃ h) C R₀ (near_fam h₃ h) k hR hv hv k le_rfl
  unfold classValue
  refine hU.bi.tsum (fun u _ => Finset.subset_univ _) (fun u _ => Finset.subset_univ _) fun u u' huu => ?_
  have s : (𝐔).sup u' = (𝐔).sup u := (hU.sub u u' huu).2.trans Finset.image_id
  have s' : hul (d:=d) (J:=J) ((𝐔).sup u') = hul (d:=d) (J:=J) ((𝐔).sup u) := congrArg (fun S => hul (d:=d) (J:=J) S) s
  by_cases q : hul (d:=d) (J:=J) ((𝐔).sup u) = T
  · rw [if_pos q,if_pos (s'.trans q)]
    exact congrArg Complex.re (hU.val u u' huu (ω,∅) (ω',∅) ⟨H _ q,fun _ _ => Iff.rfl⟩ Y)
  · rw [if_neg q,if_neg fun e => q (s'.symm.trans e)]

theorem iso_sum (hD : D.Good) (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J)
    (hR : ∀ i < k, R₁ ≤ C.Rj R₀ i ∧ C.Rj R₀ i ≤ R₂ ∧ 0 ≤ C.Rj R₀ i)
    (hv : ∀ i < k, SInv (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).1
      (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).2 (C.Rj R₀ i) (2^i))
    (Y : FH.C.Fld) {X : Finset Cell} (hX : X.Nonempty)
    (h₁ : 4*((cdiam X:ℝ)+1/2) < d) (h₂ : 4*((cdiam X:ℝ)+1/2) < J) (a : Site) (j : ℤ) {ω ω' : HB d J}
    (R : Rot a (cutOf J j) ω.1 ω'.1) :
    classValue 𝐔 ω ∅ Y (projection d J X) = classValue 𝐔 ω' ∅ Y (projection d J (shiftCells a j X)) := by
  classical
  obtain ⟨z₀,h₀⟩ := hX
  let I := iso (d:=d) (J:=J) a (cutOf J j) P hor (g:=g) h₃ h (pos (z0 (reduceCell d J z₀))) h₁ h₂
  obtain ⟨ru,-,hU,-⟩ := stage_iso I C R₀ (lab_fam hD h₃ h _ h₁ h₂) k hR hv hv k le_rfl
  have im : ∀ S : Finset (RC d J), @Finset.image _ _ (Classical.decEq _) I.φ S = Finset.image (β:=RC d J) (rc a (cutOf J j)) S :=
    fun S => congrArg (fun i => @Finset.image _ _ i (rc a (cutOf J j)) S) (Subsingleton.elim _ _)
  have w1 : ∀ S : Finset (RC d J), hul S = projection d J X → S ⊆ I.W := fun S e => ball_of h₀ e
  have w2 : ∀ S : Finset (RC d J), hul S = projection d J (shiftCells a j X) → S ⊆ I.W' := by
    intro S e
    obtain ⟨S₀,rfl⟩ : ∃ S₀ : Finset (RC d J), S = Finset.image (β:=RC d J) (rc a (cutOf J j)) S₀ :=
      ⟨S.image (rc a (cutOf J j)).symm,by rw [Finset.image_image]; simp⟩
    rw [proj_shift,hul_rc] at e
    exact Finset.image_subset_image (ball_of h₀ e)
  unfold classValue
  refine hU.bi.tsum (fun u hu => w1 _ (by by_contra h; exact hu (if_neg h)))
    (fun u hu => w2 _ (by by_contra h; exact hu (if_neg h))) fun u u' huu => ?_
  have s : (𝐔).sup u' = Finset.image (β:=RC d J) (rc a (cutOf J j)) ((𝐔).sup u) :=
    (hU.sub u u' huu).2.trans (congrArg (fun i => @Finset.image _ _ i (rc a (cutOf J j)) _) (Subsingleton.elim _ _))
  have s' : hul (d:=d) (J:=J) ((𝐔).sup u') = projection d J (shiftCells a j X) ↔
      hul (d:=d) (J:=J) ((𝐔).sup u) = projection d J X := by
    refine Iff.trans (Eq.congr_left (congrArg (fun S => hul (d:=d) (J:=J) S) s)) ?_
    rw [proj_shift,hul_rc]
  by_cases q : hul (d:=d) (J:=J) ((𝐔).sup u) = projection d J X
  · rw [if_pos q,if_pos (s'.2 q)]
    exact congrArg Complex.re (hU.val u u' huu (ω,∅) (ω',∅) ⟨R,I.M0⟩ Y)
  · rw [if_neg q,if_neg fun e => q (s'.1 e)]

theorem inside {X : Finset Cell} (hJ : 4 ≤ J) (hf : fits d J X) : Inside J (sT J X) X := by
  intro z hz
  have h := (hf.2 _ (Finset.mem_image_of_mem _ hz)).2
  refine ⟨?_,h.2⟩
  have l := (lo_at hf.1 fun z => z.2).2 z hz
  unfold sT
  omega

/-- **translation of the fibre sums**: at the actual place, at any closed history that matches h
weakly on X, and at the standard place, at any history that shows the translated h -/
theorem core (hD : D.Good) (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J)
    (hR : ∀ i < k, R₁ ≤ C.Rj R₀ i ∧ C.Rj R₀ i ≤ R₂ ∧ 0 ≤ C.Rj R₀ i)
    (hv : ∀ i < k, SInv (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).1
      (stage C R₀ (famC (F0B b ε P hor d J κ g)) i).2 (C.Rj R₀ i) (2^i))
    (Y : FH.C.Fld) {X : Finset Cell} (hJ : 4 ≤ J) (hf : fits d J X)
    (h₁ : 4*((cdiam X:ℝ)+1/2) < d) (h₂ : 4*((cdiam X:ℝ)+1/2) < J)
    {H : History} {ω ν : HB d J} (cl : cls J ω.1) (L : LookAt X H ω)
    (N : Shw (shiftCells (sA d X) (sT J X) X) (H.shift (sA d X) (sT J X)) ν) :
    classValue 𝐔 ω ∅ Y (projection d J X) = classValue 𝐔 ν ∅ Y (img d J X) := by
  obtain ⟨ω₁,ω',R,Q,A⟩ := move (inside hJ hf) ω cl (sA d X)
  have L' := Q.look L
  have L'' : Look (shiftCells (sA d X) (sT J X) X) (H.shift (sA d X) (sT J X)) ω' := by
    intro z hz t ht
    obtain ⟨-,t0,t1⟩ := hf.2 z hz
    have mt : md J t = t := by
      refine md_uniq (k:=0) ((show (0:ℝ) ≤ z.2 by exact_mod_cast t0).trans ht.1) (ht.2.trans_le ?_) (by simp)
      exact_mod_cast t1
    have := L' z hz t ht
    rwa [mt] at this
  rw [near_sum h₃ h hR hv Y _ fun S e => A S e.le,iso_sum hD h₃ h hR hv Y hf.1 h₁ h₂ (sA d X) (sT J X) R]
  exact near_sum h₃ h hR hv Y _ fun S e => Look.agree (fun z hz => (hf.2 z hz).2) e.le L'' (Look.of_show N)
end core
end FH.TT
#print axioms FH.TT.core
