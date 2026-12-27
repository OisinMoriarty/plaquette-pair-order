/-
  Optimize the dyadic cut for piecewise fields. The face cost must be supplied only for the original box.
-/
import FH.SH_WBlocks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {V H : ℝ}

def surfaceC (X : FHG.Fix3) (C₀ K : ℝ) := toll X.X.P₀ + trim X C₀ K

theorem surfaceC_pos (h : X.Ok) (h0 : 0 < C₀) (hk : 1 ≤ K) : 0 < surfaceC X C₀ K :=
  add_pos_of_nonneg_of_pos (toll_nn _) (trim_pos h h0 hk)

theorem chargesC_pos (h : X.Ok) (h0 : 0 < C₀) (hk : 1 ≤ K) (hc : 0 ≤ Cs)
    (ps : ℝ) (v : 0 ≤ V) : 0 < chargesC X Cs ps C₀ K V := by
  have h1 := bottomC_nn X hc ps v
  have h2 := surfaceC_pos h h0 hk
  unfold surfaceC at h2
  unfold chargesC
  positivity

theorem Setup.profile (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (f : Profile c.P F X.σ) (hf : AddVert F) (hm : IsMeas F) (v : 0 ≤ V) (hv : Ceiling F V)
    (hn : (mesh n:ℝ) ≤ w) (hq : Large Q (mesh n)) (hs : (mesh n:ℝ) ≤ s) :
    Bound rk c G F Q s
      (f.expense (quad X Cb C₀ K) (surfaceC X C₀ K) (chargesC X Cs ps C₀ K V) n Q) := by
  have ha := (quad_pos h.ok hb h.c0 h.k1).le
  have h₃ := (chargesC_pos h.ok h.c0 h.k1 hc ps v).le
  unfold surfaceC
  rw [← h.toll_eq]
  exact (f.cut h.paper hf hm ha h₃ hq hs (h.blocks hc hb f hf hm v hv n hn)).mono
    (f.initial h.ok.x.g11.1.le Q n)

theorem mesh_chosen (hw : (mesh 0:ℝ) ≤ w) :
    ∃ n, (mesh n:ℝ) ≤ w ∧ w ≤ 2 * (mesh n:ℝ) := by
  obtain ⟨n,_,g,_,hr⟩ := select_mesh (j₀:=0) (w:=4*w) (fun _ => True)
    (by linarith) trivial
  exact ⟨n,by linarith,by linarith [hr.resolve_right (not_not.mpr trivial)]⟩

theorem Setup.profile_est (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (f : Profile c.P F X.σ) (hf : AddVert F) (hm : IsMeas F) (v : 0 ≤ V) (hv : Ceiling F V)
    (hw : (mesh 0:ℝ) ≤ w) (hq : Large Q w) (hs : w ≤ s)
    (hd : ∀ n, (mesh n:ℝ) ≤ w → f.total n Q ≤ H * w^X.σ) :
    Bound rk c G F Q s
      (c.P.p * Q.vol + quad X Cb C₀ K * f.e Q +
        (2 * surfaceC X C₀ K) * (Q.vol * w^(-1+X.σ)) + chargesC X Cs ps C₀ K V * (H * w^X.σ)) := by
  obtain ⟨n,hn,hl⟩ := mesh_chosen hw
  have hp := zero_lt_one.trans_le (mesh_one n)
  have hV : Large Q (mesh n) := ⟨hn.trans hq.1,hn.trans hq.2.1,hn.trans hq.2.2⟩
  refine (h.profile hc hb f hf hm v hv hn hV (hn.trans hs)).mono ?_
  unfold Profile.expense scale
  refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left (hd n hn)
    (chargesC_pos h.ok h.c0 h.k1 hc ps v).le)
  have h1 := twice hp hn hl (show 0 ≤ X.σ from h.ok.x.g11.1.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (volume_nn Q)
  rw [wt (hp.trans_le hn)]
  linarith only [mul_le_mul_of_nonneg_left h2 (surfaceC_pos h.ok h.c0 h.k1).le]

#print axioms Setup.profile_est
end FH.QG.SH.MF
