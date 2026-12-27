/-
A word witness in the original valB fibre is locally in general position.
This includes clocks on integer boundaries. The two hull facts follow
the arithmetic in FH.SY_Time.
-/
import FH.Inset_Meas
import FH.R6_Pref
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Inset
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.RiskH.General Classical
variable {X Y : Finset (RC d J)} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

lemma tj_succ (m : ℤ) : PA.tj J  (((PA.tj J  (m - 1)) : ℕ) + 1) = PA.tj J m := by
  apply Fin.ext
  have p := NeZero.pos J
  have := Int.emod_nonneg (m - 1) (b := J) (by omega)
  simp only [PA.tj]; rw [Int.toNat_of_nonneg this]; congr 1
  rw [Int.emod_add_emod]; congr 1; ring
lemma hul_cell {Y : Finset (RC d J)} {x : Pl d} {t : ℝ} (h : cellR (x, t) ∈ Y) : (x, PA.tj J ⌊t⌋) ∈ hul (d := d) (J := J) Y := by
  classical
  unfold hul; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  unfold cellR at h; dsimp only at h
  split_ifs at h
  · refine .inr ⟨2, .inr ⟨_, ?_, h⟩⟩
    unfold nxt; rw [if_neg (by decide), if_neg (by decide)]
    exact Prod.ext rfl (tj_succ _)
  · exact .inl h

variable {Z : Finset Cell} {w : History}

theorem visible_free (hZ : ∀ z ∈ Z, 0 ≤ z.2 ∧ z.2 < J)
    (hw : Shw Z w ω) (hX : hul X ⊆ Z.image fun z => (tp d z.1,tj J z.2))
    {e : EvT d} (he : Touch X t e) (ha : (t,.inl e) ∈ acs ω.1) : isEv Z w t e := by
  obtain ⟨i,hi⟩ := mem_acs'.mp ha
  have ht : 0 < t ∧ t < J := (Prod.mk.inj hi).1 ▸ ω.2.tm i
  obtain ⟨u,hu,hc⟩ := he
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (hX (hul_cell hc))
  have e1 : tp d z.1 = u.1 := congrArg Prod.fst eq
  have f1 : ⌊t⌋ < (J:ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
  have e2 : z.2 = ⌊t⌋ := PB.tj_inj (hZ z hz) ⟨Int.floor_nonneg.mpr ht.1.le,f1⟩
    (congrArg Prod.snd eq)
  have hc' : t ∈ cellTime z.2 := by rw [e2]; exact ⟨Int.floor_le t,Int.lt_floor_add_one t⟩
  exact ((hw z hz t hc').2 (.inl e) ⟨u,hu,e1.symm⟩).mp ha

theorem on_show (hZ : ∀ z ∈ Z, 0 ≤ z.2 ∧ z.2 < J)
    (hw : Shw Z w ω) (hX : hul X ⊆ Z.image fun z => (tp d z.1,tj J z.2)) :
    On X ω.1 := by
  intro t e f te tf me mf
  have h1 := visible_free hZ hw hX te me
  have h2 := visible_free hZ hw hX tf mf
  obtain ⟨u,hu,_⟩ := te
  have hv := (h2.1 u).mpr ((h1.1 u).mp hu)
  obtain ⟨i,hi⟩ := mem_acs'.mp me
  obtain ⟨j,hj⟩ := mem_acs'.mp mf
  obtain ⟨hti,hai⟩ := Prod.mk.inj hi
  obtain ⟨htj,haj⟩ := Prod.mk.inj hj
  by_cases eq : i = j
  · subst j; exact Sum.inl.inj (hai.symm.trans haj)
  exact (ω.2.dj i j eq (hti.trans htj.symm) u (hai.symm ▸ hu) u (haj.symm ▸ hv) rfl).elim

theorem witness {A : Finset Cell} (hf : fits d J A)
    (hw : Shw (shiftCells (sA d A) (sT J A) A) w ω) (hx : hul X = img d J A) :
    ∃ ν : HB d J, Simple ν.1 ∧ agB X ω ν :=
  ⟨rep X ω,simple (on_show (fun z hz => (hf.2 z hz).2) hw (show hul X ⊆ img d J A from hx.le)),agree _ _⟩

end FH.RiskH.Inset
#print axioms FH.RiskH.Inset.witness
