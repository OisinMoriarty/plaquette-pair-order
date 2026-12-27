/-
Toll: two facts on histories that the comparison needs. A filling of the record of a closed history is
closed. A view of a history without free pins shows no pin.
-/
import FH.Clip_Fit
import FH.Clip_Ready
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.NP.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {V : CbB d J} {e : ExB d J} {G G₁ : Finset (MkB d J)} {n : ℕ} {ts : Fin n → ℝ}
variable {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d} {ω₀ : HB d J}

theorem filled_closed (cl : cls J ω₀.1) (he : extC V.1 ω₀.1 G₁ = e) (hG : Interior V.1 G)
    (ht : ts ∈ Ti V.1 J n) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) : cls J (filled V G e ev w ts) := by
  have S := Clip.same_ext he hG ht hk
  have hl : V.1.len < J := by
    have e : V.1.len = V.1.s := V.2.1.2.2.2
    have := V.2.2.1
    have := V.2.2.2.2.1
    linarith
  constructor
  · intro i x p hp _
    by_cases q : inS V.1 x ∧ inT V.1 J ((filled V G e ev w ts).2 i)
    · exact hk.1 i x p hp q
    · have m := (S.act _ (ext_act (by rw [hp]; rfl) q)).1 (mem_acs'.2 ⟨i,rfl⟩)
      obtain ⟨j,hj⟩ := mem_acs'.1 m
      have t := hc.tm i
      have hj1 : ω₀.1.2 j = (filled V G e ev w ts).2 i := congrArg Prod.fst hj
      have hj2 : ω₀.1.1.2.2 j = (filled V G e ev w ts).1.2.2 i := congrArg Prod.snd hj
      rw [(ext_vl hl hc ω₀.2 S t.1.le ((Exp_iff V.1 hl x t.1 t.2).1 q)).2,← hj1]
      exact cl.1 j x p (by rw [hj2]; exact hp) trivial
  · intro x
    by_cases q : seam V.1 J x
    · exact hk.2.2 x q
    · have ex : Exp V.1 J x J := by
        unfold Exp
        by_cases a : inS V.1 x
        · right
          rw [if_neg fun b => q ⟨a,b⟩]
          exact .inr (mdR_pos _).2
        · exact .inl a
      rw [(ext_vl hl hc ω₀.2 S (Nat.cast_nonneg J) ex).1,cl.2 x]
      exact (S.wd x q).symm

/-- at g = 0 the prefix is not cut off by a pin -/
theorem view_pin {X : Finset Cell} {h : History} {ω : HB d J} {g : ℝ} (v : Clip.Vs X h ω)
    (f : Fine g ω.1) : ¬ (g = 0 ∧ pinIn X h) := by
  rintro ⟨g0,a,ha,hp,u,hu,z,hz,zx,zt⟩
  have fl : ⌊a.t⌋ = z.2 := Int.floor_eq_iff.2 ⟨zt.1,zt.2⟩
  obtain ⟨b,m,pb,s⟩ := (v.pin a.t).1 ⟨a,ha,rfl,hp,u,hu,by rw [fl,← zx]; exact hz⟩
  cases b with
  | inl b =>
    have := f.2 g0 _ b m
    exact Bool.false_ne_true (this.symm.trans pb)
  | inr b =>
    obtain ⟨c,rfl⟩ := v.neutral _ _ m s
    cases pb
end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.filled_closed
#print axioms FH.RiskH.NP.Toll.view_pin
