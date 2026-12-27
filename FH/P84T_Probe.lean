import FH.P84T_Inherit
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical Cut
open FH.P84R (recordAt Dom TM)
open FHG.Anchor (Copy Inner)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W B : Window G}
  {F : FHG.Flag} {L : Names G} {Fl : List FHG.Flag} {r₀ rm u : ℝ}
  {P : Params} {H : ℝ≥0∞} {h : FHG.THist}

def view (A : Fold d J G) (L : Names G) (x : V3) (u : ℝ) : Window G :=
  if h : Sparse d J (Q3 x u) then (realize h A L).choose else shell G

theorem view_spec (A : Fold d J G) (L : Names G) (x : V3) (a : 2*u < d) (b : d ≤ J) :
    Wide A (view A L x u) ∧ Tracks A (view A L x u) L (Q3 x u) := by
  have p : Sparse d J (Q3 x u) := sparse_box a (a.trans_le (by exact_mod_cast b))
  rw [view,dif_pos p]
  exact (realize p A L).choose_spec

def monitor (A : Fold d J G) (L : Names G) (F : FHG.Flag) :=
  view A L F.x (8+2*F.r)

def probe (A : Fold d J G) (L : Names G) (P : Params) (H : ℝ≥0∞)
    (F : FHG.Flag) (h : FHG.THist) :=
  F.probR P H (recordAt h actual (localG A (monitor A L F)))

def probes (A : Fold d J G) (L : Names G) (P : Params) (H : ℝ≥0∞)
    (Fl : List FHG.Flag) (h : FHG.THist) :=
  (Fl.map fun F => probe A L P H F h).prod

structure Sized (d J : ℕ) (F : FHG.Flag) : Prop where
  dom : Dom d J F.x
  lo : 1024 ≤ F.r
  hi : 8*F.r ≤ d
  per : d ≤ J

theorem Sized.fits (s : Sized d J F) (A : Fold d J G) (L : Names G)
    (q : Reads F Q) :
    A.Covers (monitor A L F) Q ∧ Labels A (monitor A L F) L Q := by
  have z := view_spec (u:=8+2*F.r) A L F.x (by linarith [s.lo,s.hi]) s.per
  exact ⟨z.1.cover (q.inner s.lo s.dom s.hi s.per),z.2.read q s.lo le_rfl⟩

theorem relocate_zero (F : FHG.Flag) : relocate 0 0 F = F := by
  have v : RiskH.Translate.point 0 0 = 0 := by ext <;> simp [RiskH.Translate.point]
  have e (ph : Phase) : RiskH.Translate.adjust 0 ph = ph := by simp [RiskH.Translate.adjust]
  simp [relocate,v,e]

theorem same_test {l m : Box → Record}
    (r : 0 ≤ F.r) (e : ∀ Q, Reads F Q → RiskH.Translate.Related Q 0 0 (l Q) (m Q)) :
    F.probR P H m = F.probR P H l := by
  have t := flag (a:=0) (j:=0) (R:=l) (R':=m) (P:=P) (H:=H) r
    (fun Q a => by rw [zero_shift]; exact e Q a)
  rwa [relocate_zero] at t

theorem probe_eq (s : Sized d J F)
    (t : ∀ Q, Reads F Q → A.Covers W Q ∧ Labels A W L Q) :
    probe A L P H F h = F.probR P H (recordAt h actual (localG A W)) := by
  apply same_test (by linarith [s.lo])
  intro Q a
  obtain ⟨k,l⟩ := t Q a
  obtain ⟨m,n⟩ := s.fits A L a
  refine ⟨fun x _ => by simp [recordAt],fun x _ => by simp [recordAt],?_⟩
  rw [show RiskH.Translate.move 0 0 = id from funext move_zero,List.map_id]
  exact List.Perm.append_left _ (l.agree_caps n k m)

theorem probe_meas (A : Fold d J G) (L : Names G) (P : Params) (H : ℝ≥0∞) (F : FHG.Flag) :
    TM d J G (probe A L P H F) :=
  fun w _ ev => P84R.flag_meas (K.rkK_M b₀) _ _ _ _ w _ _ ev F

theorem probes_meas (A : Fold d J G) (L : Names G) (P : Params) (H : ℝ≥0∞) (Fl : List FHG.Flag) :
    TM d J G (probes A L P H Fl) := by
  induction Fl with
  | nil => exact fun _ _ _ => measurable_const (a:=1)
  | cons F Fl ih => exact (probe_meas A L P H F).mul ih

theorem probe_le : probe A L P H F h ≤ 1 :=
  P84R.flag_le F _ _ _

theorem probes_le : probes A L P H Fl h ≤ 1 := by
  induction Fl with
  | nil => exact le_rfl
  | cons F Fl ih => exact (mul_le_of_le_one_right' ih).trans probe_le

theorem start_names (g : FHGR.U.GraphOkT d J G) (z : FHG.FlagsOkT r₀ rm d J Fl)
    (lo : 1024 ≤ r₀) (hi : 8*rm ≤ d) (b : d ≤ J) :
    ∃ L : Names (FHG.anchorG G), ∀ (P : Params) (H : ℝ≥0∞) (h : FHG.THist),
      probes (initial (FHG.Anchor.ok g)) L P H Fl h =
        P84R.flags P H actual (atlas g) Fl h := by
  obtain ⟨L,t⟩ := initial_names g z lo
  refine ⟨L,fun _ _ _ => congrArg List.prod (List.map_congr_left fun F m => ?_)⟩
  have s : Sized d J F :=
    ⟨z.dom F m,lo.trans (z.scale F m).1,by linarith [(z.scale F m).2],b⟩
  exact probe_eq (W:=shell (FHG.anchorG G)) s (fun Q a =>
    ⟨(wide_initial g).cover (a.inner s.lo s.dom s.hi s.per),t F m Q a⟩)

#print axioms view_spec
#print axioms Sized.fits
#print axioms same_test
#print axioms probe_eq
#print axioms probe_meas
#print axioms probes_meas
#print axioms probe_le
#print axioms probes_le
#print axioms start_names
end P84T
