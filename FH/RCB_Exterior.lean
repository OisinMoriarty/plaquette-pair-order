import FH.RCB_Local

/-
A fixed exterior determines the final word on Q for every successful filling. All ordering arguments preserve tied events.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open FH.BR FH.HX.Cu FH.RiskF.Surgery
open Classical
variable {Q V : Box} {S : Surgery} {rk : RankRule} {Φ : MPot} {ε : ℝ}
variable {U W Y : History} {M N : Marks} {E : ExtM} {X : Finset Cell}

open FH.R4
open FH.HX.Sh hiding tmE
variable {l m : List Timed} {x : Site} {u v : Word} {lam : Record} {h : History}

theorem split_lt {α : Type} (tm : α → ℝ) {l : List α} (h : So' tm l) (t : ℝ) : l = l.filter (fun a => decide (tm a < t)) ++ l.filter fun a => decide (t ≤ tm a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : tm a < t
    · rw [List.filter_cons, List.filter_cons, if_pos (by simpa using ha), if_neg (by simpa using ha), List.cons_append, ← ih h2]
    · rw [List.filter_eq_nil_iff.2 (fun b hb => ?_), List.nil_append, List.filter_eq_self.2 fun b hb => ?_]
      · rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h1 b hb; simp only [decide_eq_true_eq]; linarith
      · rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h1 b hb; simp only [decide_eq_true_eq]; linarith

def Within (Q : Box) (l : List Timed) := ∀ a ∈ l,
  Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us,u.x ∈ Q.sites

theorem joined_mirror (r : Mirror V l m) (a : List Timed) :
    Mirror V (chron (a ++ l)) (chron (a ++ m)) := by
  intro x t n
  rw [sky,sky,alx_chron,alx_chron,fib_append,fib_append,alx_append,alx_append]
  refine congrArg (List.append _) ?_
  unfold FH.HX.Sh.fib
  rw [alx_filter x l (fun s => decide (s=t)),alx_filter x m (fun s => decide (s=t))]
  exact r x t n

theorem absent (hin : Within Q l) : Mirror Q l [] := by
  intro x t n
  refine List.filter_eq_nil_iff.2 ?_
  intro q hq a
  obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hq
  obtain ⟨hy2,hx⟩ := List.mem_filter.1 hy
  obtain ⟨u,hu,rfl⟩ := of_decide_eq_true hx
  obtain ⟨i,j,k⟩ := hin _ hy2
  have e : y.t = t := of_decide_eq_true a
  exact n ⟨k u hu,e ▸ i,e ▸ j⟩

theorem begin_word (hin : Within Q l) (h2 : ∀ x ∈ Q.sites,wordAt h.w h.acts Q.t0 x = lam.wlo x)
    (hx : x ∈ Q.sites) : wordAt h.w (chron (h.acts ++ l)) Q.t0 x = lam.wlo x := by
        rw [← h2 x hx]
        unfold wordAt
        have : chron ((chron (h.acts ++ l)).filter fun a => decide (a.t ≤ Q.t0)) = chron (h.acts.filter fun a => decide (a.t ≤ Q.t0)) := by
          refine chron_fib fun s => ?_
          have g : (fib s l).filter (fun a => decide (a.t ≤ Q.t0)) = [] := List.filter_eq_nil_iff.2 fun a ha => by
            have := (hin a (List.mem_of_mem_filter ha)).1; simpa using this
          have g' : fib s ((chron (h.acts ++ l)).filter fun a => decide (a.t ≤ Q.t0)) = (fib s (chron (h.acts ++ l))).filter fun a => decide (a.t ≤ Q.t0) := by unfold fib; rw [List.filter_comm]
          rw [g', fib_chron, fib_append, List.filter_append, g, List.append_nil]; unfold fib; rw [List.filter_comm]
        rw [this]

theorem middle_word (hin : Within Q l) (hl : So' Timed.t l)
    (h1 : ∀ a ∈ h.acts, ∀ u ∈ a.us, ¬ (u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1))
    (hx : x ∈ Q.sites) : alx x l = mid Q x (chron (h.acts ++ l)) := by
        unfold mid
        refine fibg_ext Prod.fst (alx_sorted hl x) ((alx_sorted (chron_so _) x).filter _) fun s => ?_
        rw [List.filter_comm, alx_chron, fib_append, alx_append]
        have e1 : (alx x l).filter (fun q => decide (q.1 = s)) = alx x (fib s l) := (alx_filter x l fun r => decide (r = s)).symm
        rw [e1, List.filter_append]
        have mem : ∀ {l : List Timed} {q : Al}, q ∈ alx x (fib s l) → ∃ a ∈ l, a.t = s ∧ q.1 = s ∧ ∃ u ∈ a.us, u.x = x := fun hq => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
          obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
          obtain ⟨a3, a4⟩ := List.mem_filter.1 a1
          exact ⟨a, a3, of_decide_eq_true a4, of_decide_eq_true a4, of_decide_eq_true a2⟩
        rw [List.filter_eq_nil_iff.2 fun q hq => ?_, List.nil_append, List.filter_eq_self.2 fun q hq => ?_]
        · obtain ⟨a, a1, a2, a3, -⟩ := mem hq
          have := hin a a1; rw [a3, ← a2]; simpa using ⟨this.1, this.2.1⟩
        · obtain ⟨a, a1, a2, a3, u, u1, u2⟩ := mem hq
          simp only [decide_eq_true_eq]; rw [a3, ← a2]
          exact fun hh => h1 a a1 u u1 ⟨by rw [u2]; exact hx, hh.1, hh.2⟩

def afterQ (Q : Box) (h : History) (lam : Record) : Word := fun x =>
  (ch ((alx x (chron h.acts)).filter fun p => decide (Q.t1 ≤ p.1)) (lam.whi x)).getD (lam.whi x)

theorem end_word (hin : Within Q l) (hl : So' Timed.t l) (e : ExtFits Q lam h)
    (r : ExtV Q lam h) (d : Driven Q l lam.wlo lam.whi) :
    Driven Q (chron (h.acts ++ l)) h.w (afterQ Q h lam) := by
  obtain ⟨v,z,a⟩ := d
  obtain ⟨w,y⟩ := Option.isSome_iff_exists.1
    (r l hin ⟨v, by rw [chron_id hl];exact z,a⟩)
  refine ⟨w,y,fun x hx => ?_⟩
  have u := (run_ch ..).1 y x
  rw [split_at Prod.fst (alx_sorted (chron_so _) x) Q.t0,ch_append,word_ch (chron_so _) y,
    begin_word hin e.lo hx,Option.bind_some] at u
  have i : (alx x (chron (h.acts ++ l))).filter (fun p => decide (Q.t0 < p.1)) =
      mid Q x (chron (h.acts ++ l)) ++
      (alx x (chron h.acts)).filter (fun p => decide (Q.t1 ≤ p.1)) := by
    have rm := joined_mirror (absent hin) h.acts
    rw [List.append_nil] at rm
    rw [← rm.restrict (chron_so _) (chron_so _) (p:=fun s => decide (Q.t1 ≤ s))
      (fun _ ht b => not_lt_of_ge (of_decide_eq_true ht) b.2.2)]
    conv_lhs => rw [split_lt Prod.fst ((alx_sorted (chron_so _) x).filter _ : So' Prod.fst
      ((alx x (chron (h.acts ++ l))).filter fun p => decide (Q.t0 < p.1))) Q.t1]
    rw [List.filter_filter,List.filter_filter]
    refine congrArg₂ List.append (List.filter_congr fun _ _ => by rw [Bool.eq_iff_iff];simp [and_comm])
      (List.filter_congr fun _ _ => ?_)
    rw [Bool.eq_iff_iff];simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact and_iff_left_of_imp (fun h => (ends Q).trans_le h)
  rw [i,← middle_word hin hl e.out hx,ch_append,(run_ch ..).1 z x,a x hx,Option.bind_some] at u
  unfold afterQ
  rw [u];rfl
#print axioms end_word
#print axioms joined_mirror
end FH.RiskC
end

/-
Sitewise equality of merged histories across a cut and the resulting common reference price.
-/


open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open FH.BR FH.HX.Cu FH.RiskF.Surgery
open Classical
variable {Q V : Box} {S : Surgery} {rk : RankRule} {Φ : MPot} {ε : ℝ}
variable {U W Y : History} {M N : Marks} {E : ExtM} {X : Finset Cell}

open FH.R4
open FH.HX.Sh hiding tmE
variable {l m : List Timed} {x : Site} {u v : Word} {lam : Record} {h : History}

theorem agree_far (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v) (sub : V.sites ⊆ Q.sites)
    {X} (s : ∀ z ∈ X, ¬ cm V z) : AgreeOn X ⟨u,l⟩ ⟨u,m⟩ := by
  intro z hz
  have k (t) (a : t ∈ cellTime z.2) : ¬ inside V z.1 t := fun g =>
    s z hz ⟨g.1,g.2.1.trans a.2,a.1.trans_lt g.2.2⟩
  refine ⟨fun t h => r.word hl hm dl dm sub _ _ (k t h),?_⟩
  have key : ∀ (l : List Timed) (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)),
      ((l.filter fun a => @decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) (I a)).map
      fun a => (a.t, a.us.filter (fun u => decide (u.x = z.1)), a.pin)) =
      (alx z.1 l).filter fun q => @decide (q.1 ∈ cellTime z.2) (Classical.propDecidable _) :=
    fun l I => by
      unfold alx;rw [List.filter_map,List.filter_filter]
      congr 1; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  dsimp only
  exact (key l _).trans ((r.restrict hl hm
    (p:=fun t => @decide (t ∈ cellTime z.2) (Classical.propDecidable _))
    (fun _ e => k _ (of_decide_eq_true e))).trans (key m _).symm)

theorem agree_join (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l lam.wlo lam.whi) (dm : Driven Q m lam.wlo lam.whi) 
    (sub : V.sites ⊆ Q.sites) (b : FH.U.ExtOk E Q lam) (i : Within Q l) (j : Within Q m) 
    (s : ∀ z ∈ X, ¬ cm V z) :
    AgreeOn X (hist E ⟨lam.wlo,l⟩) (hist E ⟨lam.wlo,m⟩) := by
  cases E with
  | open_ => exact agree_far r hl hm dl dm sub s
  | cond h a =>
    exact agree_far (joined_mirror r h.acts) (chron_so _) (chron_so _)
      (end_word i hl b.1 b.2.1 dl) (end_word j hm b.1 b.2.1 dm) sub s

theorem agree_trans {X : Finset Cell} {U W Y : History}
    (a : AgreeOn X U W) (b : AgreeOn X W Y) : AgreeOn X U Y :=
  fun z hz => ⟨fun t ht => ((a z hz).1 t ht).trans ((b z hz).1 t ht), 
    (a z hz).2.trans (b z hz).2⟩

theorem strict_parent (h : S.Valid) (r : Str S.V X) : Str S.Q X := by
  intro y hy
  obtain ⟨l,t⟩ := r y hy
  exact ⟨h.sub.1 l,fun u hu => ⟨h.sub.2.1.trans_lt (t u hu).1,
    (t u hu).2.trans_le h.sub.2.2⟩⟩

def InTime (Q : Box) (ℓ : List Ev) := ∀ y ∈ ℓ,Q.t0 < y.1 ∧ y.1 < Q.t1
variable {L I ℓ : List Ev} {G : Graph} {n : List Timed} {t : Template S lam L}
theorem time_of_mix (h : S.Valid) (w : InTime S.Q t.whole) (a : Mix S.V L I ℓ) : 
    InTime S.Q ℓ := by
  intro y hy
  rcases List.mem_append.1 (a.perm.mem_iff.1 hy) with p|p
  · exact w _ (t.mix.perm.mem_iff.2 (List.mem_append_left _ p))
  exact ⟨h.sub.2.1.trans_lt (a.kept y p).2.1, (a.kept y p).2.2.trans_le h.sub.2.2⟩

structure Context (t : Template S lam L) (E : ExtM) : Prop where
  ok : FH.U.ExtOk E S.Q lam
  wall : Unrestr S.Q lam
  time : InTime S.Q t.whole

def auxP (t : Template S lam L) (E : ExtM) (Φ : MPot) :=
  common S E Φ ⟨lam.wlo,events lam S.Q S.G t.whole⟩

theorem linked (h : S.Valid) (d : Context t E)
    (p : t.Seen (events lam S.Q G ℓ) n) (hn : So' Timed.t n)
    (a : Mix S.V L I ℓ) (z : FH.QG.SH.MF.Valid S.Q lam G ℓ)
    (im : ∀ X, Str S.V X → (∀ v ∈ X,v ∉ S.capCells) → visible X G.marks = visible X N)
    (om : ∀ X, fringe S E X → visible X (marks E G.marks) = visible X (marks E S.G.marks)) :
    Linked S E ⟨lam.wlo,events lam S.Q S.G t.whole⟩ ⟨lam.wlo,events lam S.Q G ℓ⟩
      ⟨t.start,n⟩ G.marks N := by
  have he : FHGR.U.ExtOk (sX E) S.Q lam := by cases E <;> exact d.ok
  have i := z.inside d.wall (time_of_mix h d.time a)
  have j := t.valid.inside d.wall d.time
  obtain ⟨v,hr,hv⟩ := p.drive
  obtain ⟨w,mk⟩ := ext_agree he (chron_so _) i hr hv
  refine ⟨fun X r => agree_trans (w X (strict_parent h r)) ((p.visible h (chron_so _) hn).1 X r),
    fun X r => agree_join p.ext (chron_so _) (chron_so _) p.drive t.ref_driven h.sub.1 d.ok
      i j r.2.1,?_,om⟩
  intro X r q
  rw [visible,marks,List.filter_append,mk X (strict_parent h r),List.nil_append]
  exact im X r q

#print axioms linked
#print axioms agree_join
end FH.RiskC
end

/-
Energy comparison in the original exterior. The child is open.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site}
variable {L I ℓ : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {E : ExtM} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ} {q : ℝ≥0∞}

def parentE (E : ExtM) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (ℓ : List Ev) := energy c E Q lam G Fl (fixed c.P G b) ℓ
def centerE (E : ExtM) (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ) (Fo : List Flag) :=
  net S.Q S.graph (displacement S.graph b) + premium Fo +
    c.P.τ*c.P.μ*t.auxO + auxP t E c.Φ + b 2 * (t.auxO - c.P.ν * (S.Q.vol - S.V.vol))

set_option maxHeartbeats 600000 in
theorem delta_before (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (ct : Context t E) (a' : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ)
    (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I))
    (g : Weak c.P.ε₀ c.Φ) (hb : n3 b ≤ 1) :
    parentE E c b S.Q lam S.G Fl ℓ ≤ centerE E t c b Fo + (S.costIn fee+3) +
      localE c b S.V t.bare S.G Fi I := by
  have a := p.occ h (chron_so _) (chron_so _)
  change _ = _ + occupation S.V t.bare.wlo _ at a
  have m := cut_cost h g (linked (N:=S.G.marks) h ct p (chron_so _) a' z 
    (fun _ _ _ => rfl) (fun _ _ => rfl))
  have d : pot c.Φ E S.Q lam S.G ℓ - pot c.Φ .open_ S.V t.bare S.G I -
      auxP t E c.Φ ≤ 3*S.charges+3 := (abs_le.1 m).2
  simp only [centerE,parentE,localE,energy,fixed,Surgery.costIn]
  rw [a]
  linarith only [d,k.pay,S.net_fee h hb]

set_option maxHeartbeats 600000 in
theorem delta_after (h : S.Valid)
    (ct : Context t E) (a' : Mix S.V L I ℓ) (z : Valid S.Q lam S.graph ℓ)
    (p : t.Seen (events lam S.Q S.graph ℓ) (events t.wall S.V Graph.empty I))
    (g : Weak c.P.ε₀ c.Φ) (Fo : List Flag) (b) :
    centerE E t c b Fo + localE c b S.V t.wall Graph.empty [] I ≤
      S.costOut + 3 + parentE E c b S.Q lam S.graph Fo ℓ := by
  have a := p.occ h (chron_so _) (chron_so _)
  change _ = _ + occupation S.V t.wall.wlo _ at a
  have m := cut_cost h g (linked (N:=[]) h ct p (chron_so _) a' z
    (fun _ r j => S.free_inner h r j) (fun _ r => match_fringe h r))
  have d : -(3*(S.charges:ℝ)+3) ≤ pot c.Φ E S.Q lam S.graph ℓ -
      pot c.Φ .open_ S.V t.wall Graph.empty I - auxP t E c.Φ := (abs_le.1 m).1
  have n : net S.V Graph.empty (displacement Graph.empty b) = 0 := by simp [net,Graph.empty]
  simp only [centerE,parentE,localE,energy,fixed,Surgery.costOut,n,show premium []=0 from rfl]
  rw [a]
  linarith only [d]


#print axioms delta_before
#print axioms delta_after
end FH.RiskC
end

/-
The parent payoff and its measurability at any rate, with the actual exterior retained.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site}
variable {L I ℓ : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {E : ExtM} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ} {q : ℝ≥0∞}

theorem cash_meas (h : FH.U.MeasOk rk) (hΦ : Weak c.P.ε₀ c.Φ)
    (E : ExtM) (Q : Box) (hp : plain lam) (G : Graph) (Fl : List Flag)
    {F : Tilt G} (hm : IsMeas F) : Borel (cash rk c E Q lam G Fl F) := by
  intro n k
  simp only [cash_eq rk c E Q hp G Fl F 0,base_eq]
  have a := hm.work_zero c.P Q lam n k
  have b := FH.K.wt_meas c.P c.g 0 hΦ.meas E G.marks Q lam.wlo lam.whi (presG Q lam G) k
  have d := odds_borel h c.P c.H Fl Q hp G n k
  exact ((measurable_const.mul (measurable_const.add a).exp.ennreal_ofReal).mul b).mul d

def pay (E : ExtM) (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (o : Option Box) (e : Option Flag) : Pay := fun ℓ =>
  cash rk c E Q lam G Fl (fixed c.P G b) ℓ *
    gate rk c Q lam G o ℓ * test rk c Q lam G e ℓ

def total (E : ExtM) (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (o : Option Box) (e : Option Flag) :=
  mass Q (pay E rk c b Q lam G Fl o e)

theorem pay_borel (m : FH.U.MeasOk rk) (p : plain lam) (g : Weak c.P.ε₀ c.Φ)
    (v : ∀ R ∈ o, Visit R) (G : Graph) (Q : Box) (Fl) (e) (b) :
    Borel (pay E rk c b Q lam G Fl o e) := by
  intro k a
  exact ((cash_meas m g E Q p G Fl (fixed_meas _ _ _) k a).mul
    (gate_borel m p G Q c v k a)).mul (test_borel m p G Q c e k a)

theorem pay_valid (u : pay E rk c b Q lam G Fl o e ℓ ≠ 0) : Valid Q lam G ℓ := by
  by_contra n
  exact u (by rw [pay,cash,if_neg n,zero_mul,zero_mul])

theorem total_eq (p : plain lam) :
    total E rk c b Q lam G Fl none none =
      Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) := by
  unfold total pay
  simp only [gate,test,mul_one]
  exact fixed_mass rk c E Q p G Fl b

theorem total_some (p : plain lam) (F : Flag) :
    total E rk c b Q lam G Fl none (some F) =
      Zw rk c.P c.g b c.Φ E Q lam G c.H Fl
        (fun fl => F.prob rk c.P c.H ⟨Q,lam,G,fl,false⟩) := by
  unfold total pay
  simp only [gate,test,mul_one]
  rw [exchange rk c E Q p G Fl (fixed c.P G b) b]
  simp only [fixed_change,Real.exp_zero,ENNReal.ofReal_one,one_mul,chance_eq rk _ _ _ Q p]

theorem pay_on (z : Valid Q lam G ℓ) :
    pay E rk c b Q lam G Fl o e ℓ =
    kernels c b Q G ℓ * expE (parentE E c b Q lam G Fl ℓ) * votes rk c Q lam G Fl o e ℓ := by
  unfold pay cash
  rw [if_pos z,votes]
  unfold kernels parentE expE
  change _ * er (ℓ.map (ampL c.P c.g b)).prod * _ * _ * _ * _ = _
  simp only [mul_assoc]

theorem child_meas (m : FH.U.MeasOk rk) (p : plain lam) (g : Weak c.P.ε₀ c.Φ)
    (G : Graph) (Q : Box) (Fl) (e) (b) :
    Borel (density rk c b Q lam G Fl none e) :=
  pay_borel (E:=.open_) m p g (by simp) G Q Fl e b

theorem replacement_meas (g : Weak c.P.ε₀ c.Φ) (rk : RankRule)
    (b : Fin 3 → ℝ) (Q : Box) (lam : Record) :
    Borel (density rk c b Q lam Graph.empty [] none none) := by
  intro k e
  simp only [empty_weight]
  exact FH.K.wt_meas _ _ _ g.meas _ _ _ _ _ _ _

#print axioms pay_borel
#print axioms total_some
#print axioms pay_on
end FH.RiskC
end
