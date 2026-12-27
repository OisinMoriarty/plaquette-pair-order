/-
  The records in the direct recursion for Operation A. The parameter
  R is the smallest allowed side. Splitting stops below 2 R. The raw
  data are inherited from the root and all newly opened slots have
  one common separation δ, a negative power of the root side.
-/
import FH.SH_ATight
noncomputable section
namespace FH.QG.SH.A
open FH FH.HX.Sh FH.HX.Cu FH.Fin FH.QG.SH.B Finset
variable {I : Finset Face} {v : V8} {P : Params} {c : DConst} {Pal : Palette}
    {Q W : Box} {lam r : Record} {a R δ M : ℝ} {u : Face → ℝ} {i : ℕ}

def spend (P : Params) (W : Box) := 8 * ((P.B : ℝ)^2 + 8) * W.s^2

structure Raw (P : Params) (a : ℝ) (Q : Box) (lam : Record) (T : Tile) : Prop where
  fl : |flux P Q lam T| ≤ rate a (T.width Q) * T.width Q ^ 2
  cnt : T.f.temporal = false → (KP Q lam T : ℝ) ≤ T.width Q ^ 2 / 100
  mob : T.f.temporal = true → Mobile (T.sites Q) (if T.f = .tlo then lam.wlo else lam.whi)

structure Setup (Pal : Palette) (P : Params) (c : DConst) (Q : Box) (lam : Record) (a R δ M : ℝ) : Prop where
  hd : D1 P c
  hk : KOk P c c.k₀
  fit : Pal.Fits P.B
  room : 2 * (P.B^2+16) ≤ Pal.N
  fit0 : Pal.lo Pal.N ≤ Q.len / 2 ^ lastLevel P.B Q.s
  cut : (P.B : ℝ) ≤ R
  ha : 0 ≤ a
  tiny : ∀ s, R ≤ s → large * rate a s ≤ 1 / 1024 ∧ large * rate a s ≤ c.hstar
  hδ : 0 < δ
  gap : δ ≤ Pal.gap
  cap : 4 * δ * (M + 1) ≤ Pal.len
  raw : ∀ T ∈ allTiles P.B Q, R ≤ T.width Q → Raw P a Q lam T

structure Node (Pal : Palette) (P : Params) (c : DConst) (Q : Box) (lam : Record) (a R δ M : ℝ)
    (i : ℕ) (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) : Prop where
  base : ∃ Y An em, Nd Pal P c Q lam ∅ δ Y An (M - 2 * spend P W) (lastLevel P.B Q.s) i W r I u em
  size : R ≤ W.s
  depth : lastLevel P.B W.s + i = lastLevel P.B Q.s
  anch : Anchors I u (rate a W.s)
  half : ∀ b ∈ r.acts, b.kind = .half
  plane : ∀ b ∈ r.acts, ∀ j ≤ 2 ^ lastLevel P.B W.s, δ ≤ |b.t - tplane W (lastLevel P.B W.s) j|
  site : r.acts.Pairwise fun b b' => b.u.x = b'.u.x → δ ≤ |b.t - b'.t|

namespace Setup
variable (H : Setup Pal P c Q lam a R δ M)
include H
theorem B_pos : 0 < P.B := by exact_mod_cast (show (0 : ℝ) < P.B by linarith [B8 H.hd])
theorem Rbig : 8192 ≤ R := (B8 H.hd).trans H.cut

variable (n : Node Pal P c Q lam a R δ M i W r I u)
include n
theorem raw_at {T : Tile} (ht : T ∈ allTiles P.B W) (hf : T.f ∈ I) (hs : R ≤ T.width W) :
    Raw P a W r T := by
  obtain ⟨Y, An, em, h⟩ := n.base
  obtain ⟨hm, ef, -, ew, eo, es, ex⟩ := h.raw _ ht hf
  have hh := H.raw _ hm (by rw [ew]; exact hs)
  constructor
  · rw [← (flux_of_raw ef eo es ex).1, ← ew]; exact hh.fl
  · intro hl
    unfold KP
    rw [← eo, ← ew]
    exact hh.cnt (ef ▸ hl)
  · intro ht
    have hc := hh.mob (ef ▸ ht)
    rw [es ht, ef] at hc
    refine mobile_congr ?_ hc
    intro x hx
    split
    next h => exact (ex x hx).1 h
    next h =>
      have he : T.f = .thi := by cases hf : T.f <;> simp [hf,Face.temporal] at h ht ⊢
      exact (ex x hx).2 he

theorem control (hs : 2 * R ≤ W.s) : Control P W r I u (rate a (W.s / 2)) := by
  obtain ⟨Y, An, em, h⟩ := n.base
  have h0 : 0 < W.s := by linarith [H.Rbig]
  have hb : 2 * (P.B : ℝ) ≤ W.s := by linarith [H.cut]
  have big := big_of H.hd (by linarith [B8 H.hd]) (by linarith [B8 H.hd]) h.near
  have hJ := last_half H.B_pos hb
  have hL := wr_of H.hd hb h.near rfl
  have rg : Rg W r := by
    refine ⟨h.wf,h.foot,h.dep,fun b h' => ?_,?_⟩
    · have := h.pne b h' (2 ^ lastLevel P.B (W.s/2) * 1) (by rw [hJ,pow_succ]; omega)
      rwa [hJ,pt_J] at this
    · have h1 := hL.len
      have h2 := div_le_self W.hlen.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
        (n := lastLevel P.B (W.s/2) + 1))
      linarith [hL.lo, hL.B8]
  have qm (v f) : quarter v f ∈ allTiles P.B W := emb_mem H.B_pos hb v (FH.X.top_mem _ _ _)
  have qw (v f) : (quarter v f).width W = W.s/2 := by
    rw [quarter, emb_width, Tile.width, ch_s]
    simp
  refine ⟨big, rg, h.net, h0, rate_nn H.ha _, area_one H.ha (by linarith [H.Rbig]),
    n.anch.mono (rate_mono (by linarith) (by linarith) _), fun v f _ hf => ?_, fun v f _ hf => ?_⟩
  · have e := (H.raw_at n (qm v f) (by rw [quarter, emb_f]; exact hf) (by rw [qw]; linarith)).fl
    rwa [qw] at e
  · have e := (h.reg f hf).r1 _ (qm v f) (emb_f _ _)
    rw [qw] at e
    calc
      _ ≤ |flux P W r (quarter v f) - u f * (W.s/2)^2| + |u f * (W.s/2)^2| := by
        convert abs_add_le (flux P W r (quarter v f) - u f * (W.s/2)^2) (u f * (W.s/2)^2) using 2
        rw [sub_add_cancel]
      _ ≤ _ := by rw [abs_mul (u f), abs_of_nonneg (sq_nonneg (W.s/2))]; linarith

end Setup
#print axioms Setup.control
end FH.QG.SH.A
