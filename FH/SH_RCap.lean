/-
  A signed prefix on a raw temporal tile. The cap-order test is
  applied at the exact tile of the root, retaining all multiplicities.
  Added actions cost at most two units each, including their possible
  contribution to the total cap imbalance.
-/
import FH.SH_RMobile
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

variable {f : Face}

theorem no_half {l : List Action} (hl : ∀ a ∈ l, a.kind ≠ .half) :
    sumDn l = sumDn (l.filter fun a => a.kind = .cap) +
      sumDn (l.filter fun a => a.kind = .added) := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    have hh := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    cases he : a.kind with
    | half => exact (hl a List.mem_cons_self he).elim
    | cap | added => simp [sumDn,he] at hh ⊢; linarith only [hh]

theorem swap_filter (l : List Action) (b c : Action → Bool) :
    (l.filter b).filter c = (l.filter c).filter b := by
  rw [List.filter_filter,List.filter_filter]
  exact List.filter_congr fun a _ => Bool.and_comm _ _

theorem pref_cap {l : List Action} (hl : ∀ a ∈ l, a.kind ≠ .half) (θ : ℝ)
    (hcap : |sumDn ((l.filter fun a => a.kind = .cap).filter fun a => decide (a.t < θ))| ≤
      |sumDn (l.filter fun a => a.kind = .cap)| + 1) :
    |(sumDn (l.filter fun a => decide (a.t < θ)) : ℝ)| ≤
      |(sumDn l : ℝ)| + 4 * (l.filter fun a => a.kind = .added).length + 1 := by
  let ls := l.filter fun a => a.kind = .added
  have h1 := no_half hl
  have h2 := no_half (l := l.filter fun a => decide (a.t < θ)) fun a ha =>
    hl a (List.mem_filter.1 ha).1
  rw [swap_filter l _ (fun a => a.kind = .cap),swap_filter l _ (fun a => a.kind = .added)] at h2
  have ha := abs_sumDn_le ls
  have hb := abs_sumDn_le (ls.filter fun a => decide (a.t < θ))
  have hc : ((ls.filter fun a => decide (a.t < θ)).length:ℤ) ≤ (ls.length:ℤ) :=
    Int.ofNat_le.mpr (List.length_filter_le _ _)
  have hp : |sumDn (l.filter fun a => a.kind = .cap)| ≤ |sumDn l| + 2 * ls.length := by
    have he : sumDn (l.filter fun a => a.kind = .cap) = sumDn l - sumDn ls := by
      dsimp only [ls]; linarith only [h1]
    rw [he]
    exact (abs_sub _ _).trans (add_le_add le_rfl ha)
  have hs : |sumDn (l.filter fun a => decide (a.t < θ))| ≤ |sumDn l| + 4 * ls.length + 1 := by
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    dsimp only [ls] at *
    linarith only [hcap,hp,hb,hc]
  exact_mod_cast hs

theorem Node.net_t (n : Node Pal P c Q lam h x D W r I u) (hi : f ∈ I)
    (hf : f.temporal = true) :
    |(sumDn (onTile W r (FH.X.top f)) : ℝ)| ≤ 2 * (h * W.s^2) := by
  obtain ⟨h1,h2,-⟩ := n.good_t hi hf
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  cases f <;> simp [FH.X.top,Face.temporal,flux] at hf a1 a2 ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith only [a1.1,a1.2,a2.1,a2.2]

theorem Setup.pref_t (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    (hi : f ∈ I) (hf : f.temporal = true) (θ : ℝ) :
    |(sumDn ((onTile W r (FH.X.top f)).filter fun a => decide (a.t < θ)) : ℝ)| ≤ W.s^2/100 := by
  classical
  obtain ⟨T,hm,he,-,hw,ho,-⟩ := n.raw _ (FH.X.top_mem _ _ f) hi
  have hc := (H.ord T hm (he ▸ hf) θ).1
  rw [capsOn,ho] at hc
  have hn := H.cond T hm
  rw [nAdded,ho,hw,A.top_width,κad] at hn
  have hno : ∀ a ∈ onTile W r (FH.X.top f), a.kind ≠ .half := fun a ha hk => by
    obtain ⟨ha,hf'⟩ := List.mem_filter.1 ha
    have e : a.f = f := (of_decide_eq_true hf').1
    have := ((n.data.wf a ha).2.2.2.1 hk).1
    rw [e,hf] at this
    contradiction
  refine (pref_cap hno θ hc).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (H.hx.trans H.hx1) (sq_nonneg W.s)
  have h2 := mul_le_mul_of_nonneg_right H.h₀ (sq_nonneg W.s)
  have h3 : 8192^2 ≤ W.s^2 := by gcongr; exact H.size n
  linarith only [h1,h2,h3,hn,n.net_t hi hf]

#print axioms Setup.pref_t
end FH.QG.SH.R
