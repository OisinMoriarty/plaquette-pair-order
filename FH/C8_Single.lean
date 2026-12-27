/-
One-face form of the elementary mobility argument in QF_Exc. Only regularity of the face in question is used.
-/
import FH.C8_Mob
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}

theorem mobile_base {Q : Box} {κ r : ℝ} {J : ℕ} {P : Params} {Pal : Palette} {lam : Record} {y : ℝ} (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) (hLat : ∀ b ∈ lam.acts, b.f.temporal = false) (hν : |P.ν - 1| ≤ 1 / 400) (hv : |y| ≤ 1 / 100) {f : Face} (hR : RegFace Pal P Q lam f y) (hf : f.temporal = true) {a' b'' : ℕ} (ha' : a' < 2 ^ J) (hb'' : b'' < 2 ^ J) :
    Mobile ((⟨f, J, a', b''⟩ : Tile).sites Q) (wf f lam) := by
  classical
  have r8 := h.r8
  have dd := dir h f
  have PL : ∀ j k, pl1 Q f j k = (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) ∧ pl2 Q f j k = (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := fun j k => by cases f <;> simp [Face.temporal] at hf <;> exact ⟨rfl, rfl⟩
  -- the elementary tile of `Q`
  have mT : (⟨f, J, a', b''⟩ : Tile) ∈ tilesAt (lastLevel P.B Q.s) := by rw [← hJ]; exact mem_tilesAt_D.2 ⟨rfl, ha', hb''⟩
  obtain ⟨π, hπ⟩ := hR.tem hf _ mT rfl
  set T : Tile := ⟨f, J, a', b''⟩ with hT
  have wdt := dd.2.1.1 a' ha'; have wdt2 := dd.2.1.2 b'' hb''
  rw [(PL _ _).1, (PL _ _).1] at wdt; rw [(PL _ _).2, (PL _ _).2] at wdt2
  set a0 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J a'; set a1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J (a' + 1)
  set b0 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J b''; set b1 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J (b'' + 1)
  have k1 := abs_le.1 wdt; have k2 := abs_le.1 wdt2
  have p1 : a0 + 16 ≤ a1 := (Int.cast_le (R := ℝ)).1 (by push_cast; linarith [k1.1]); have p2 : b0 + 16 ≤ b1 := (Int.cast_le (R := ℝ)).1 (by push_cast; linarith [k2.1])
  have sT : T.sites Q = Finset.Ico a0 a1 ×ˢ Finset.Ico b0 b1 := by
    rw [hT, site_rc]; ext x
    have B0 := plb h.lat f J a' ha'.le; have B1 := plb h.lat f J (a' + 1) ha'; have B2 := plb h.lat f J b'' hb''.le; have B3 := plb h.lat f J (b'' + 1) hb''
    simp only [(PL _ _).1, (PL _ _).2, xplane, if_true, one_ne_zero, if_false, Int.cast_le] at B0 B1 B2 B3
    simp only [QF.rc, Finset.mem_filter, (PL _ _).1, (PL _ _).2, Int.cast_le, Int.cast_lt, Box.sites, Finset.mem_product, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨B0.1.1.trans h.1.1, h.1.2.trans_le B1.1.2⟩, B2.2.1.trans h.2.1, h.2.2.trans_le B3.2.2⟩, h⟩⟩
  have cd : ((T.sites Q).card : ℝ) = ((a1:ℝ) - a0) * ((b1:ℝ) - b0) := by
    rw [sT, Finset.card_product, Int.card_Ico, Int.card_Ico, Nat.cast_mul]; congr 1
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
    · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
  have cd1 : 9 / 10 * r ^ 2 ≤ (T.sites Q).card := by rw [cd]; nlinarith [k1.1, k2.1]
  have nn1 : |(NP Q (wf f lam) T : ℝ) - (T.sites Q).card| ≤ (T.sites Q).card / 2 := by
    have fl := hR.r1 T (by unfold allTiles; exact Finset.mem_biUnion.2 ⟨J, Finset.mem_range.2 (by rw [← hJ]; omega), by rw [hJ]; exact mT⟩) rfl
    have hl := hLat
    have e3 := fl_tem P Q lam hf hl J a' b''
    rw [← site_rc] at e3; unfold wS at e3
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Int.cast_sum] at e3
    have e4 : flux P Q lam T = (if f = .thi then 1 else -1) * ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) := e3
    have wd : T.width Q = r := by rw [h.er]; rfl
    rw [e4, wd] at fl
    have sgn : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
    have t := abs_add_le ((if f = .thi then 1 else -1) * ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) - y * r ^ 2) (y * r ^ 2)
    rw [sub_add_cancel, abs_mul, sgn, one_mul, abs_mul, abs_of_nonneg (sq_nonneg r)] at t
    have vr : |y| * r ^ 2 ≤ 1 / 100 * r ^ 2 := by gcongr
    have t2 := abs_add_le ((NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν) ((T.sites Q).card * (P.ν - 1))
    rw [show (NP Q (wf f lam) T : ℝ) - (T.sites Q).card * P.ν + (T.sites Q).card * (P.ν - 1) = (NP Q (wf f lam) T : ℝ) - (T.sites Q).card by ring, abs_mul ((T.sites Q).card : ℝ), abs_of_nonneg (a := ((T.sites Q).card : ℝ)) (Nat.cast_nonneg (T.sites Q).card)] at t2
    have : ((T.sites Q).card : ℝ) * |P.ν - 1| ≤ (T.sites Q).card * (1 / 400) := by gcongr
    nlinarith
  have tw := (Pal.tw_ok (a0, b0) (a1 - a0).toNat (b1 - b0).toNat (NP Q (wf f lam) T) π (by omega) (by omega))
  have eR : Finset.Ico a0 (a0 + (a1 - a0).toNat) ×ˢ Finset.Ico b0 (b0 + (b1 - b0).toNat) = T.sites Q := by rw [sT]; congr 2 <;> omega
  simp only at tw; rw [eR] at tw
  have M := (tw nn1).2.2
  have on : ∀ x ∈ T.sites Q, wf f lam x = Pal.tw (T.sites Q) (NP Q (wf f lam) T) π x := fun x hx => hπ x hx
  have M' : Mobile (T.sites Q) (wf f lam) := by
    rcases M with ⟨x, hx, h⟩ | ⟨x, hx, y, hy, h, h', h''⟩
    · exact Or.inl ⟨x, hx, by rw [on x hx]; exact h⟩
    · exact Or.inr ⟨x, hx, y, hy, h, by rw [on x hx]; exact h', by rw [on x hx, on y hy]; exact h''⟩
  exact M'
end FH.C8
#print axioms FH.C8.mobile_base
