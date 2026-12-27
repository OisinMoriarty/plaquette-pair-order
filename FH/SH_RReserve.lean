/-
  Polynomial reserve for the crossing slots. The elementary raw
  tiles are elementary at the root because the widths agree. No
  assumption on root feet or lattice position is needed here.
-/
import FH.SH_RStock
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
variable {T U : Tile} {C m : ℝ}

theorem transfer_leaf {B : ℕ} (hB : 0 < B) (hs : (B:ℝ) ≤ W.s) (hw : W.s ≤ Q.s)
    (hT : T ∈ tilesAt (lastLevel B W.s)) (hU : U ∈ allTiles B Q)
    (he : U.width Q = T.width W) : U ∈ tilesAt (lastLevel B Q.s) := by
  obtain ⟨h1,h2⟩ := mem_allTiles hU
  suffices h : U.j = lastLevel B Q.s by rwa [← h]
  have ht : U.width Q < 2 * B := by
    rw [he,Tile.width,(mem_tilesAt_D.1 hT).1]
    exact (lastLevel_spec B W.s hB hs).2
  have hb : (B:ℝ) ≤ Q.s / 2 ^ lastLevel B Q.s := (lastLevel_spec B Q.s hB (hs.trans hw)).1
  by_contra hn
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show U.j + 1 ≤ lastLevel B Q.s by omega)
  rw [pow_succ] at hp
  have hh := div_le_div_of_nonneg_left (show 0 ≤ Q.s by linarith [Nat.cast_nonneg (α := ℝ) B])
    (by positivity) hp
  rw [show Q.s / (2 ^ U.j * 2) = U.width Q / 2 by unfold Tile.width;ring] at hh
  linarith only [ht,hb,hh]

theorem initial_kp (H : Setup Pal P c Q lam h δ x D) (hs : (P.B:ℝ) ≤ W.s) (hw : W.s ≤ Q.s)
    (hE : ExpOk P) (hm : m ≤ 2) (h2 : test2 P ⟨m,0,0,0⟩ Q lam)
    (hraw : RawFrom P.B Q lam W r I) (hr : RawBox Pal P h W r I u)
    (sep : FH.X.SepC Pal P C Q lam W r I) (hu : ∀ f ∉ I, |u f| ≤ x)
    (hT : T ∈ tilesAt (lastLevel P.B W.s)) :
    (KP W r T:ℝ) ≤ 2 * Q.s^3 * T.width W^2 := by
  classical
  have hs' : 1 ≤ Q.s := by linarith [B8 H.hd]
  have hs0 : 0 ≤ Q.s := by linarith
  have hw' : 8192 ≤ T.width W := (B8 H.hd).trans (width_ge H.B_pos hs (A.leaf_mem hT))
  have hw2 : 8192^2 ≤ T.width W^2 := by gcongr
  by_cases hi : T.f ∈ I
  · obtain ⟨U,hU,-,-,he,ho,-⟩ := hraw T (A.leaf_mem hT) hi
    have hU' := transfer_leaf H.B_pos hs hw hT hU he
    have hsum := single_le_sum (s := tilesAt (lastLevel P.B Q.s)) (f := KP Q lam)
      (fun _ _ => Nat.zero_le _) hU'
    rw [KP,← ho]
    have h3 : Q.s ^ (2 + 3 * P.σ) ≤ Q.s^3 := by
      have h := Real.rpow_le_rpow_of_exponent_le hs'
        (show 2 + 3 * P.σ ≤ 3 by linarith [hE.σpos,hE.s4,hE.θγ,hE.γhalf])
      norm_num at h
      exact h
    refine ((Nat.cast_le.mpr hsum).trans h2).trans ?_
    calc
      _ ≤ 2 * Q.s^3 := mul_le_mul hm h3 (by positivity) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [hw2])
  have hn : (KP W r T : ℝ) ≤ T.width W^2 := by
    cases ht : T.f.temporal
    · have ha := (hr.std _ hi).r1 T (A.leaf_mem hT) rfl
      have hb := abs_add_le (flux P W r T - u T.f * T.width W^2) (u T.f * T.width W^2)
      rw [sub_add_cancel,abs_mul (u T.f),abs_of_nonneg (sq_nonneg (T.width W))] at hb
      have hc := mul_le_mul_of_nonneg_right ((hu _ hi).trans H.hx1) (sq_nonneg (T.width W))
      have hd := A.port_count P ht ((hr.std _ hi).lat ht T hT rfl)
      linarith only [hw2,ha,hb,hc,hd]
    · have he : onTile W r T = [] := by
        refine List.filter_eq_nil_iff.2 fun a ha h => ?_
        have e : a.f = T.f := (of_decide_eq_true h).1
        have := ((hr.wf a ha).2.2.2.1 (sep.stdHalf _ ha (e ▸ hi))).1
        rw [e,ht] at this
        contradiction
      rw [KP,he,List.length_nil,Nat.cast_zero]
      positivity
  exact hn.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [one_le_pow₀ hs' (n := 3)]))

theorem reserve (H : Setup Pal P c Q lam h δ x D) (hs : (P.B:ℝ) ≤ W.s) (hw : W.s ≤ Q.s)
    (hE : ExpOk P) (hm : m ≤ 2) (h2 : test2 P ⟨m,0,0,0⟩ Q lam)
    (hraw : RawFrom P.B Q lam W r I) (hr : RawBox Pal P h W r I u)
    (sep : FH.X.SepC Pal P C Q lam W r I) (hu : ∀ f ∉ I, |u f| ≤ x) (hn : Near c W) :
    (r.acts.length:ℝ) ≤ limit P Q - 2 * A.spend P W := by
  have hf := feetOn_of_wf r hr.wf sep.foot
  have h1 : 1 ≤ Q.s := by linarith only [B8 H.hd,hs,hw]
  have h3 := one_le_pow₀ h1 (n := 3)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg W.s)
  have h5 : Q.s^3 * W.s^2 ≤ Q.s^5 := by
    rw [show Q.s^5 = Q.s^3 * Q.s^2 by ring]
    have h0 : 0 ≤ W.s := by linarith only [B8 H.hd,hs]
    gcongr
  have h6 := mul_le_mul_of_nonneg_left (show W.s^2 ≤ Q.s^5 by linarith only [h4,h5])
    (sq_nonneg (P.B:ℝ))
  rw [faces_length hf]
  have h7 := sum_le_sum fun f (_ : f ∈ (univ : Finset Face)) =>
    face_weight hn.1 hf f (lastLevel P.B W.s) (2 * Q.s^3)
      (fun _ ht _ => initial_kp H hs hw hE hm h2 hraw hr sep hu ht)
  rw [sum_const,card_univ,show Fintype.card Face = 6 by decide,nsmul_eq_mul] at h7
  push_cast at h7
  unfold limit A.budget A.spend
  linarith only [h4,h5,h6,h7,sq_nonneg W.s]

#print axioms reserve
end FH.QG.SH.R
