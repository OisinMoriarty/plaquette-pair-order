/-
The veto and the full coefficient of a primitive label. At a marked
vertex the installed unit rules out every free event and gives the
outgoing letter. At all other points the one-sided limits agree.
-/
import FH.P84S_Tokens
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CT.Tags Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.P84S
namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
    {ω : (Ysy b ε hor n).Ω} {Z : Finset (Sl n × Fin n)} {x : Sl n} {t : ℝ}
local notation "𝐘" => Ysy b ε hor n

def Untouched (ω : (Ysy b ε hor n).Ω) (x : Sl n) (t : ℝ) : Prop :=
  ∀ i, ω.2 i = t → x ∉ (𝐘).X (ω.1.2.1 i).1

theorem no_event_left (ω : (Ysy b ε hor n).Ω) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, ∀ i, ω.2 i < t → ω.2 i < u :=
  eventually_all.mpr fun i => by
    by_cases h : ω.2 i < t
    · exact ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (h k).elim

theorem no_event_right (ω : (Ysy b ε hor n).Ω) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] t, ∀ i, t < ω.2 i → u < ω.2 i :=
  eventually_all.mpr fun i => by
    by_cases h : t < ω.2 i
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (h k).elim

theorem stt_same (hs : StrictMono ω.2) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ i, u < ω.2 i → ω.2 i ≤ v → x ∉ (𝐘).X (ω.1.2.1 i).1) :
    stt ω v x = stt ω u x := by
  unfold stt
  refine stk_const _ _ _ ?_ fun i hi hj => ?_
  · exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans huv⟩
  · refine h i ?_ ((lt_Nt hs v i).mp hj)
    exact not_le.mp fun k => not_lt.mpr hi ((lt_Nt hs u i).mpr k)

theorem left_state (hs : StrictMono ω.2) (h : Untouched ω x t) :
    ∀ᶠ u in 𝓝[<] t, stt ω u x = stt ω t x := by
  filter_upwards [no_event_left ω t,eventually_mem_nhdsWithin] with u hu hut
  refine (stt_same hs (le_of_lt hut) fun i hi hj => ?_).symm
  exact h i (hj.antisymm (not_lt.mp fun k => (hu i k).not_gt hi))

theorem right_state (hs : StrictMono ω.2) :
    ∀ᶠ u in 𝓝[>] t, stt ω u x = stt ω t x := by
  filter_upwards [no_event_right ω t,eventually_mem_nhdsWithin] with u hu hut
  exact stt_same hs (le_of_lt hut) fun i hi hj => ((hu i hi).not_ge hj).elim

theorem state_free (hv : Valid true ω) (hs : StrictMono ω.2) (h : Untouched ω x t) :
    stt (m.config ω) (m.t.real t) (m.mv x) = stt ω t x := by
  cases e : m.t with
  | keep =>
    have r : m.t.rev = false := by rw [e]; rfl
    rw [← e]
    unfold stt
    rw [count_keep r,stack_keep r]
  | turn c =>
    have hs' : StrictMono (m.config ω).2 := turnClock_mono hs
    have a := left_state hs h
    have d := (turn_left c t).eventually (right_state (ω:=m.config ω) (x:=m.mv x) hs')
    have g := no_event_left ω t
    have e' : ∀ᶠ u in 𝓝[<] t, u < t := eventually_mem_nhdsWithin
    obtain ⟨u,a,d,g,hu⟩ := (a.and (d.and (g.and e'))).exists
    rw [← d,← a,← e]
    refine state hv (fun i k => ?_) x
    have q := g i (k ▸ hu)
    rw [k] at q
    exact lt_irrefl _ q

theorem after_event (hs : StrictMono ω.2) (k : Fin ω.1.1) (hx : x ∈ (𝐘).X (ω.1.2.1 k).1) :
    stt ω (ω.2 k) x = mask (Y:=𝐘) ((ω.1.2.1 k).2.2 x) := by
  have c : Nt ω.2 (ω.2 k) = k.val+1 := by
    unfold Nt
    have : (Finset.univ.filter fun i => ω.2 i ≤ ω.2 k) = Finset.Iic k := by
      ext i; simp [hs.le_iff_le]
    rw [this,Fin.card_Iic]
  unfold stt
  rw [c,stk]
  dsimp only
  rw [dif_pos k.isLt,if_pos hx]

theorem failed_letter {l : b.Λ} (h : mask (Y:=𝐘) l ≠ none) : b.prox l = .e := by
  unfold SBas.prox
  rw [dif_neg]
  intro q
  apply h
  have : b.succ l = true := by unfold SBas.succ; exact decide_eq_true q
  exact if_pos this

/-- Every vertex site has its unit in the filtered mark set. -/
theorem unit_mark (h : m.Inner ω) (χ : Bool) (hz : foot 1 n ω ⊆ Z) (k : Fin ω.1.1)
    (hx : x ∈ (𝐘).X (ω.1.2.1 k).1) {G : Finset (MkB n n)}
    (hG : ∀ z ∈ mkB b ε hor n n (ω,χ), z.cell ∈ SZr n n Z → z ∈ G) :
    ∃ s d, (ω.2 k,(Sum.inr ([(x,b.prox ((ω.1.2.1 k).2.1 x),b.prox ((ω.1.2.1 k).2.2 x))],some s,d) : Ac n))
      ∈ unB G := by
  have v : See (mkB b ε hor n n (ω,χ)) (cellR (x,ω.2 k),Role.un (ω.2 k)
      (b.prox ((ω.1.2.1 k).2.1 x)) (b.prox ((ω.1.2.1 k).2.2 x)) (ω.1.2.1 k).1.src) :=
    (seen h.s).2 (.inl ⟨k,x,hx,.inl rfl⟩)
  obtain ⟨z,hz1,q⟩ := v
  have c : z.cell = cellR (x,ω.2 k) := congrArg Prod.fst q
  have r := congrArg Prod.snd q
  have mem : z.cell ∈ SZr n n Z := by
    rw [c]
    unfold cellR
    rw [if_neg (h.open_time k)]
    exact Gate.node_mem.mpr (hz (h.at_foot k hx))
  have hzG := hG z hz1 mem
  cases z with
  | ps => cases r
  | ed => cases r
  | un y u l l' s =>
    simp only [token,role,Role.un.injEq] at r
    obtain ⟨hu,hl,hl',hs⟩ := r
    have hy : y = x := by
      change cellR (y,u.1) = _ at c
      rw [hu] at c
      unfold cellR at c
      split at c <;> exact congrArg (fun p : RC n n => p.1.1) c
    refine ⟨s,decide (s ≠ 0),mem_unB.mpr ⟨_,hzG,?_⟩⟩
    rw [← hl,← hl',← hu,← hy]
    rfl

theorem veto_to (h : m.Inner ω) (χ : Bool) (hz : foot 1 n ω ⊆ Z)
    {p p' : Input n} (hr : m.HR (SZr n n Z) p p') {G : Finset (MkB n n)}
    (hG : ∀ z ∈ mkB b ε hor n n (m.config ω,χ), z.cell ∈ SZr n n (Z.image m.mb) → z ∈ G)
    (inst : Installed p'.1.1 G) (v : veto b ε hor n n p.1.1 ω) :
    veto b ε hor n n p'.1.1 (m.config ω) := by
  classical
  have hn := h.hn
  have hs := h.s.2
  have fz : foot 1 n (m.config ω) ⊆ Z.image m.mb := by
    rw [h.foot_image]; exact Finset.image_subset_image hz
  have split : ∀ (y : Sl n) (s : ℝ), (∃ k, (m.config ω).2 k = s ∧
      y ∈ (𝐘).X ((m.config ω).1.2.1 k).1) ∨
      ∃ (x : Sl n) (t : ℝ), y = m.mv x ∧ s = m.t.real t ∧ Untouched ω x t := by
    intro y s
    by_cases c : ∃ k, (m.config ω).2 k = s ∧ y ∈ (𝐘).X ((m.config ω).1.2.1 k).1
    · exact .inl c
    · refine .inr ⟨m.mv y,m.t.real s,(m.mv_mv y).symm,(m.t.real_real s).symm,fun i e hx => c ?_⟩
      refine ⟨m.turnFin ω.1.1 i,?_,?_⟩
      · change m.t.real (ω.2 (m.turnFin _ (m.turnFin _ i))) = s
        rw [turnFin_twice,e,Sign.real_real]
      · rw [vertex_at,turnFin_twice]
        have g := (support' (m:=m) (ω.1.2.1 i) (m.mv y)).mpr hx
        rwa [mv_mv] at g
  -- the matched one-sided data at an untouched failed point
  have patch : ∀ {x : Sl n} {t : ℝ}, Untouched ω x t → stt (m.config ω) (m.t.real t) (m.mv x) ≠ none →
      stt ω t x ≠ none ∧ 0 < t ∧ t < n ∧ m.Patch x t p.1.1 p'.1.1 := by
    intro x t hu hf
    have g := hf
    rw [state_free h.v hs hu] at g
    obtain ⟨t0,t1,-⟩ := h.alive g
    obtain ⟨s0,s1,-⟩ := h.moved.alive hf
    exact ⟨g,t0,t1,hr.hist x t t0 t1 s0 s1 (R6.cell_of b ε hor hz t0.le t1 g)⟩
  constructor
  · intro i y hm ha
    rcases split y (p'.1.1.2 i) with ⟨k,e,hy⟩|⟨x,t,rfl,e,hu⟩
    · exfalso
      obtain ⟨s,d,hu⟩ := unit_mark h.moved χ fz k hy hG
      have hv := inst _ hu
      rw [e] at hv
      obtain ⟨u,hu',eu⟩ := at_iff.mp ha
      have q := same_act (ω:=p'.1) (mem_acs'.mpr ⟨i,rfl⟩) hv hu' List.mem_cons_self eu
      rw [q] at hm
      cases hm
    · by_contra hf
      rw [e] at hf
      obtain ⟨g,t0,t1,pt⟩ := patch hu hf
      have ex := pt.events (m.ac (p'.1.1.1.2.2 i)) (by
        have := (m.at_ac (x:=m.pl (d:=n) x) (a:=p'.1.1.1.2.2 i)).mpr ha
        rwa [m.pl_pl] at this)
      have q : (t,m.ac (p'.1.1.1.2.2 i)) ∈ acs p.1.1 := ex.mpr (by
        simp only [actP,m.ac_ac,← e]
        exact mem_acs'.mpr ⟨i,rfl⟩)
      obtain ⟨j,hj⟩ := mem_acs'.mp q
      obtain ⟨tj,aj⟩ := Prod.mk.inj hj
      refine g ?_
      have w := v.1 j x (by rw [aj]; simpa using hm) (by
        rw [aj]
        have := (m.at_ac (x:=m.pl (d:=n) x) (a:=p'.1.1.1.2.2 i)).mpr ha
        rwa [m.pl_pl] at this)
      rwa [show p.1.1.2 j = t from tj] at w
  · intro y s s0 s1 hf
    rcases split y s with ⟨k,rfl,hy⟩|⟨x,t,rfl,rfl,hu⟩
    · obtain ⟨s,d,hu⟩ := unit_mark h.moved χ fz k hy hG
      have q := act_letter (J:=n) (ω:=p'.1) (by omega : 2 ≤ n) (inst _ hu) List.mem_cons_self
      refine q.trans (failed_letter (n:=n) (ε:=ε) (hor:=hor) ?_)
      rwa [after_event h.moved.s.2 k hy] at hf
    · obtain ⟨g,t0,t1,pt⟩ := patch hu hf
      cases r : m.t.rev
      · exact (pt.same r).2.trans (v.2 x t t0 t1 g)
      · refine (pt.exchange r).2.trans ?_
        have a := left_state hs hu
        have c : ∀ᶠ u in 𝓝[<] t, 0 < u := (eventually_gt_nhds t0).filter_mono nhdsWithin_le_nhds
        have d : ∀ᶠ u in 𝓝[<] t, u < t := eventually_mem_nhdsWithin
        obtain ⟨u,a,c,d,q⟩ := (a.and (c.and (d.and (FH.CY.before_left p.1.1 x t)))).exists
        exact q.symm.trans (v.2 x u c (d.trans t1) (by rw [a]; exact g))

open Classical in
theorem value (hn : 16 ≤ n) (hD : D.Good) (hz : m.Fits Z)
    {θ θ' : (Ysy b ε hor n).Ω × Bool} (h : m.Link Z θ θ') (P : Params) (κ : ℝ)
    {p p' : Input n} (hr : m.HR (SZr n n Z) p p')
    (l : ((mkB b ε hor n n (orient θ)).filter fun z => z.cell ∈ SZr n n Z) ⊆ p.2)
    (l' : ((mkB b ε hor n n (orient θ')).filter fun z => z.cell ∈ SZr n n (Z.image m.mb)) ⊆ p'.2) :
    (if cfg b ε hor n n Z θ.1 then f0 b ε P hor n n κ Z p.1.1 θ.1 0 else 0) =
    (if cfg b ε hor n n (Z.image m.mb) θ'.1 then
      f0 b ε P hor n n κ (Z.image m.mb) p'.1.1 θ'.1 0 else 0) := by
  obtain ⟨ω,χ⟩ := θ
  obtain ⟨ω',χ'⟩ := θ'
  obtain ⟨⟨hc,e⟩,eχ⟩ := h
  dsimp only at hc e eχ
  subst ω' χ'
  have i := inner_of hn hD hz hc
  rw [orient_fixed _ i.q] at l
  rw [orient_fixed _ i.ticks] at l'
  have hf : foot 1 n ω = Z := hc.1.1.2
  have hf' : foot 1 n (m.config ω) = Z.image m.mb := by rw [i.foot_image,hf]
  have vt : veto b ε hor n n p.1.1 ω ↔ veto b ε hor n n p'.1.1 (m.config ω) := by
    constructor
    · exact veto_to i _ hf.le hr (fun z a c => l' (Finset.mem_filter.mpr ⟨a,c⟩)) hr.units'
    · intro v
      have s := hr.symm
      rw [← star_image] at s
      have w := veto_to (Z:=Z.image m.mb) (G:=p.2) i.moved χ hf'.le s (by
        rw [config_twice,image_back]
        exact fun z a c => l (Finset.mem_filter.mpr ⟨a,c⟩)) hr.units v
      rwa [config_twice] at w
  rw [if_pos (show cfg b ε hor n n Z ω from ⟨i.v,i.s,hf.le⟩),
    if_pos (show cfg b ε hor n n (Z.image m.mb) (m.config ω) from ⟨i.moved.v,i.moved.s,hf'.le⟩)]
  unfold f0
  rw [gamma hn hD hz,i.tilts,i.weight,i.jets,propext vt]
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.veto_to
#print axioms FH.P84S.Motion.value
