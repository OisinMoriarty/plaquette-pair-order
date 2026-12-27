/-
  Hypotheses carried by the raw recursion. The side cutoff D is a
  bound on bad tile widths, and not a lower bound on the terminal
  side. Only a terminal needs all its times distinct.
-/
import FH.SH_RClock
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

def cut (P : Params) (h : ℝ) (W : Box) (r : Record) (I : Finset Face) : Prop :=
  2 * (P.B:ℝ) ≤ W.s ∧
  ∀ v f, tch v f → f ∈ I → ¬ Bad P h W r (A.quarter v f)

def limit (P : Params) (Q : Box) := A.budget P.B * Q.s ^ 5

structure Setup (Pal : Palette) (P : Params) (c : DConst) (Q : Box) (lam : Record)
    (h δ x D : ℝ) : Prop where
  hd : D1 P c
  hk : KOk P c c.k₀
  fit : Pal.Fits P.B
  room : 2 * (P.B^2+16) ≤ Pal.N
  dh : 0 < h
  hx : h ≤ x
  area : 1 ≤ x * (P.B:ℝ)^2
  tiny : A.large * x ≤ 1 / 1024
  low : A.large * x ≤ c.hstar
  largeD : (P.B:ℝ) ≤ D
  qδ : qAp P Q.s ≤ δ
  gap : δ ≤ Pal.gap
  cap : 4 * δ * (limit P Q + 1) ≤ Pal.len
  ord : CapOrd P.B Q lam
  cond : CondQ P Q lam
  h₀ : P.h₀ ≤ 1/1024

structure Node (Pal : Palette) (P : Params) (c : DConst) (Q : Box) (lam : Record)
    (h x D : ℝ) (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) : Prop where
  near : Near c W
  size : (P.B:ℝ) ≤ W.s
  root : W.s ≤ Q.s
  data : RawBox Pal P h W r I u
  foot : ∀ a ∈ r.acts, a.foot = faceFoot a.f a.u.x a.t
  dep : ∀ a ∈ r.acts, faceDepth W a.f a.u.x a.t ≤ 8
  half : ∀ a ∈ r.acts, a.f ∉ I → a.kind = .half
  site : FH.X.SiteGap Pal r I
  raw : RawFrom P.B Q lam W r I
  bad : ∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P h W r T → T.width W ≤ D
  anch : A.Anchors I u x
  nac : (r.acts.length : ℝ) ≤ limit P Q - 2 * A.spend P W
  clk : I.Nonempty → Clock P (qAp P Q.s) lam W r I (relevant I)
  full : I.Nonempty → ¬ cut P h W r I → Clock P (qAp P Q.s) lam W r I (fun _ => True)

namespace Setup
variable (H : Setup Pal P c Q lam h δ x D)
include H

theorem B_pos : 0 < P.B := by exact_mod_cast (show (0 : ℝ) < P.B by linarith [B8 H.hd])
theorem x0 : 0 < x := H.dh.trans_le H.hx
theorem hx1 : x ≤ 1/1024 := (le_mul_of_one_le_left H.x0.le A.large_one).trans H.tiny
omit H in
theorem q0 : 0 < qAp P Q.s := Real.exp_pos _
theorem hδ : 0 < δ := Setup.q0.trans_le H.qδ

variable (n : Node Pal P c Q lam h x D W r I u)
include n
theorem size : 8192 ≤ W.s := (B8 H.hd).trans n.size
theorem wk {T : Tile} (ht : T ∈ allTiles P.B W) : 8192 ≤ T.width W :=
  (B8 H.hd).trans (width_ge H.B_pos n.size ht)
theorem kn : Kn c W.s ≤ W.s / 8 := kn_le H.hd (H.size n) n.size

theorem control (hi : I.Nonempty) (hs : cut P h W r I) : A.Control P W r I u x := by
  have h0 : 0 < W.s := by linarith [H.size n]
  have hb := hs.1
  have big := big_of H.hd (by linarith [B8 H.hd]) (by linarith [B8 H.hd]) n.near
  have hJ := last_half H.B_pos hb
  have hL := wr_of H.hd hb n.near rfl
  have rg : Rg W r := by
    refine ⟨n.data.wf,n.foot,n.dep,fun b h' => ?_,?_⟩
    · by_cases hf : b.f ∈ I
      · have := (n.clk hi).plane b h' (Or.inl hf) (2 ^ lastLevel P.B (W.s/2) * 1)
          (by rw [hJ,pow_succ]; omega)
        rw [hJ,pt_J] at this
        exact FH.X.ne_of_sep Setup.q0 this
      exact miss H.hd n.near hb H.fit n.data.wf h' (n.half _ h' hf) (n.data.std _ hf)
    · have h1 := hL.len
      have h2 := div_le_self W.hlen.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
        (n := lastLevel P.B (W.s/2) + 1))
      linarith [hL.lo,hL.B8]
  have qm (v f) : A.quarter v f ∈ allTiles P.B W := emb_mem H.B_pos hb v (FH.X.top_mem _ _ _)
  have qw (v f) : (A.quarter v f).width W = W.s/2 := by
    rw [A.quarter,emb_width,Tile.width,ch_s]
    simp
  have one : 1 ≤ x * (W.s / 2)^2 :=
    H.area.trans (mul_le_mul_of_nonneg_left (by gcongr;linarith) H.x0.le)
  refine ⟨big, rg, n.data.net, h0, H.x0.le, one, n.anch, fun v f hv hf => ?_, fun v f _ hf => ?_⟩
  · have e := flux_le_of_good (hs.2 v f hv hf)
    rw [qw] at e
    exact e.trans (mul_le_mul_of_nonneg_right H.hx (sq_nonneg _))
  · have e := (n.data.std f hf).r1 _ (qm v f) (emb_f _ _)
    rw [qw] at e
    calc
      _ ≤ |flux P W r (A.quarter v f) - u f * (W.s/2)^2| + |u f * (W.s/2)^2| := by
        convert abs_add_le (flux P W r (A.quarter v f) - u f * (W.s/2)^2) (u f * (W.s/2)^2) using 2
        rw [sub_add_cancel]
      _ ≤ _ := by rw [abs_mul (u f), abs_of_nonneg (sq_nonneg (W.s/2))]; linarith

end Setup
#print axioms Setup.control
end FH.QG.SH.R
