/-
Exact interior data for the zero-rate kernel with any exterior. Only disjoint-site ties are allowed by Can.
-/
import FH.CY_TPrimitive
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

structure InTrial (Q : Box) (e : ExB d J) (G : Finset (MkB d J)) (ω : Hs d) : Prop where
  can : Can J ω
  kin : Kin Q J e.1 e.2.1 ω
  dep : ∀ z ∈ G, 0 < PA.dep Q z.cell
  free : countAt Q J ω = 0
  units : Units Q G ω
  acts : acs e.2.2.1 = (acs ω).filter fun a => ¬inA Q J a

theorem zero_ae (P : Params) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ ω ∂kerC P 0 Q G e, countAt Q J ω.1 = 0 := by
  have m : Measurable fun x : HB d J => rate 0 Q J x.1 :=
    (rate_meas (d:=d) 0 Q).comp measurable_subtype_coe
  rw [ker_coupled P le_rfl,ae_withDensity_iff m]
  refine ae_of_all _ fun x k => ?_
  by_contra a
  exact k (by simp [rate,zero_pow a])

theorem trial_ae (P : Params) (V : CbB d J) (h : HB d J) (A : Finset (MkB d J))
    (k : ∀ z ∈ G, 0 < dep V.1 z.cell) :
    ∀ᵐ ω ∂kerC P 0 V.1 G (extC V.1 h.1 A), InTrial V.1 (extC V.1 h.1 A) G ω.1 := by
  let e := extC V.1 h.1 A
  have kin : ∀ᵐ x ∂kerC P 0 V.1 G e, Kin V.1 J e.1 e.2.1 x.1 :=
    ker_ae _ _ _ (Kin_meas _ _ _) fun _ _ _ _ _ hi => hi
  filter_upwards [kin,zero_ae P V.1 G e,Units.ae P 0 V.1 G e,
    glueC (P:=P) (g:=0) V G A e k] with x c z u b
  refine ⟨x.2,c,k,z,u,?_⟩
  change acs e.2.2.1 = _
  rw [← b h rfl]
  exact acs_mkH' _ _

theorem InTrial.plain (r : InTrial Q e G ω) : NoSrc G := by
  intro z hz
  cases z with
  | ps | ed => rfl
  | un x t b b' s =>
    let z : MkB d J := .un x t b b' s
    let a : ℝ × Ac d := (t.1,.inr ([(x,b,b')],some s,decide (s ≠ 0)))
    have ha : a ∈ unB G := mem_unB.mpr ⟨z,hz,rfl⟩
    have k := free_of_in r.free (r.units.2 _ ha) (mark_at r.dep ha).2.1
    exact not_not.mp (show ¬s ≠ 0 from k)

theorem InTrial.list (r : InTrial Q e G ω) :
    ((acs ω).filter fun a => decide (inA Q J a ∧ isMk a.2 = true)).Perm (unB G) := by
  have nd : (acs ω).Nodup := (srt_pw r.can).imp (fun {_ _} i e => i.ne (congrArg _ e))
  have nd' : (unB G).Nodup := G.nodup_toList.filterMap fun _ _ _ h k => FH.PC.act_inj h k
  refine (List.perm_ext_iff_of_nodup (nd.filter _) nd').mpr ?_
  intro a
  rw [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,i,m⟩
    obtain ⟨j,rfl⟩ := mem_acs'.mp ha
    exact r.units.1 j i m
  intro ha
  obtain ⟨m,i,_⟩ := mark_at r.dep ha
  exact ⟨r.units.2 a ha,i,m⟩

#print axioms trial_ae
#print axioms InTrial.list
end FH.CY
