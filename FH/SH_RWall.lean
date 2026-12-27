/-
  A given standard face may have times coinciding with other faces.
  Each still misses the bisecting plane. The new crossing sites are
  strictly interior, so a given half-action cannot act at one of them.
-/
import FH.SH_RTiming
import FH.L8_Wall
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record}
    {D : PD} {s : D.K → ℝ}

theorem miss (hd : D1 P c) (hN : Near c Q) (hs : 2 * (P.B : ℝ) ≤ Q.s)
    (hfit : Pal.Fits P.B) (hw : WellFormed Q lam)
    {b : Action} (hb : b ∈ lam.acts) (hh : b.kind = .half)
    {z : ℝ} (hr : RegFace Pal P Q lam b.f z) : b.t ≠ pt Q 1 := by
  intro he
  have h8 := B8 hd
  have hB : 0 < P.B := by
    have : (0:ℝ) < P.B := by linarith
    exact_mod_cast this
  have w := wr_of hd hs hN rfl
  have fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (lastLevel P.B (Q.s / 2) + 1) :=
    le_trans hfit (by linarith [w.len, w.lo])
  have feet := FH.X.foot_of hw hb (fun hk => by rw [hh] at hk; contradiction)
  let j := lastLevel P.B (Q.s / 2)
  obtain ⟨k, hk, l, hl, hfoot, -⟩ := tile_partition hN.1 b.f (j + 1) b.foot feet
  have ht := ((hw b hb).2.2.2.1 (hh)).1
  have hmem : (⟨b.f,j+1,k,l⟩ : Tile) ∈ tilesAt (lastLevel P.B Q.s) := by
    rw [last_half hB hs]
    exact mem_tilesAt_D.2 ⟨rfl,hk,hl⟩
  obtain ⟨r, hr, h1, h2⟩ := (hr.lat ht _ hmem rfl).2 b (List.mem_filter.2 ⟨hb, by simp [hfoot]⟩)
  change tplane Q (j + 1) l + Pal.lo r ≤ b.t at h1
  change b.t ≤ tplane Q (j + 1) l + Pal.lo r + Pal.len at h2
  have t := pt_J Q j 1
  have g := Pal.hgap
  rcases Nat.lt_or_ge l (2 ^ j * 1) with hle|hle
  · have hm := tplane_lt Q (j + 1) hle
    rw [t] at hm
    change Pal.lo Pal.N ≤ Q.len / 2 ^ (j + 1) at fit
    linarith [lo_mono Pal hr]
  · have hm := tplane_le Q (j + 1) hle
    rw [t] at hm
    linarith [lo_ge Pal r]

theorem inside_new (h : Big Q) (hw : Wid Q D.J) (hr : WellFormed Q lam)
    {b : Action} (hb : b ∈ lam.acts) (hh : b.kind = .half) (κ : D.K) (i : Fin 2) :
    b.u.x ≠ (aK D Q s i κ).u.x := by
  have hi  := FH.L8.interior h hw (τ := lo2 D κ.1) κ.1.2.1.2 i
  intro he
  change b.u.x = site Q D.J (lo2 D κ.1) i at he
  dsimp only at hi
  rw [← he] at hi
  have ht := ((hr b hb).2.2.2.1 hh).1
  have hf := (hr b hb).2.2.2.2 (by simp [hh])
  cases eq : b.f <;> simp [eq, Face.temporal, hh] at ht hf <;> omega


#print axioms miss
#print axioms inside_new
end FH.QG.SH.R
