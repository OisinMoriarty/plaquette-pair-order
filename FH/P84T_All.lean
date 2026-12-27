/-
The whole induction on (number of flags, number of edges). Open are only the
terminal cut without flags, and Theorem B.13 on the torus (`ScreenAt`).
-/
import FH.P84T_FlagStep
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.RiskF (expE shield)
open FH.P84R (expW paid fresh)
open FHG (Fld Fix3 Par Model prm tvol)
open FHGR (Hof)
open FHGR.U (Adm3 Loc7)

variable {d J : ℕ} {Fl l : List FHG.Flag} {F : FHG.Flag} {r₀ rm : ℝ}

/-- all premiums together are at most a constant times the volume -/
theorem load_total (ok : FHG.FlagsOkT r₀ rm d J Fl) (lo : 1 ≤ r₀) (hi : 8*rm ≤ d) (per : d ≤ J) :
    load Fl ≤ 500*tvol d J := by
  let one (F : FHG.Flag) : FH.Flag := ⟨F.x,F.r,1,.half,false,F.law⟩
  have dJ : (d:ℝ) ≤ J := by exact_mod_cast per
  have d₀ : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have J₀ : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have A0 : 0 ≤ 125*tvol d J := by unfold tvol; positivity
  have p : Packed (Fl.map one) (125*tvol d J) := by
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map]
      refine ok.disj.imp fun {F F'} h => ?_
      have z := h 0
      rw [FH.P84R.shifted_box,FH.P84R.move_zero] at z
      exact z
    · intro F m
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      change (1:ℝ) ≤ 2
      norm_num
    intro T ht
    refine ⟨Set.Icc (-(2*d:ℝ)) (3*d) ×ˢ (Set.Icc (-(2*d:ℝ)) (3*d) ×ˢ Set.Icc (-(2*d:ℝ)) (J+2*d)),?_,?_⟩
    · rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have a : (3*d-(-(2*d:ℝ)))*((3*d-(-(2*d:ℝ)))*(J+2*d-(-(2*d:ℝ)))) ≤ 125*tvol d J := by
        unfold tvol
        nlinarith [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr dJ)]
      nlinarith
    intro F m _ z hz
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,a',b,b',e,e'⟩ := ok.dom p i
    have r := (ok.scale p i).2
    obtain ⟨u,v,w⟩ := hz
    have u' := abs_le.mp u
    have v' := abs_le.mp v
    have w' := abs_le.mp w
    change -(16*p.r) ≤ z.1-p.x.1 ∧ z.1-p.x.1 ≤ 16*p.r at u'
    change -(16*p.r) ≤ z.2.1-p.x.2.1 ∧ z.2.1-p.x.2.1 ≤ 16*p.r at v'
    change -(16*p.r) ≤ z.2.2-p.x.2.2 ∧ z.2.2-p.x.2.2 ≤ 16*p.r at w'
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt rm (show (1:ℝ) < 4 by norm_num)
  have b := p.bound A0 j le_rfl
    (fun F m => by
      obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
      simpa using lo.trans (ok.scale _ i).1)
    (fun F m => by
      obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
      simpa using (ok.scale _ i).2.trans hj.le)
  have e : premium (Fl.map one) = load Fl := by
    unfold premium load
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun F _ => ?_)
    exact one_mul _
  rw [← e]
  refine b.trans_eq ?_
  ring

/-- the other flags stay away from the centre of a flag -/
theorem apart_head (ok : FHG.FlagsOkT r₀ rm d J (F::l)) (lo : 0 ≤ r₀) :
    ∀ F' ∈ l, ¬FH.P84R.Near d J F.x F'.x (16*F'.r) := by
  rintro F' m ⟨o,n⟩
  have h := (List.pairwise_cons.mp ok.disj).1 F' m o
  rw [FH.P84R.shifted_box] at h
  refine Set.disjoint_left.mp h (RiskF.center_mem3 _ ?_) n
  linarith [(ok.scale F List.mem_cons_self).1]

namespace Arena
variable [FHGR.U.Item3] {c : Arena} {M : Model} {X : Fix3} {q : Par}
  {μ m g Clow C' ε Cs C4 rm D R : ℝ} {k : ℕ} {y : Fld}

/-- the same arena with fewer flags -/
def thin (c : Arena) (l : List FHG.Flag) (Λ : ℝ) : Arena :=
  { c with Fl := l, cost := owed Λ c.G + load l }

theorem World.thin (h : World c M X q μ m g k y d J ε Cs C4 rm D R) (s : l.Sublist c.Fl) :
    World (c.thin l q.Λ) M X q μ m g k y d J ε Cs C4 rm D R :=
  { h with
    cost := rfl
    flags := ⟨fun F m => h.flags.scale F (s.subset m),fun F m => h.flags.dom F (s.subset m),
      fun F m => h.flags.emb F (s.subset m),h.flags.disj.sublist s,
      fun F m => h.flags.law F (s.subset m)⟩
    unit := fun F m => h.unit F (s.subset m) }

/-- the arena in which one flag has become the test -/
theorem pull_flag (h : c.Fl = F::l) (Λ : ℝ) (k : c.cost = owed Λ c.G + load c.Fl)
    (e : Option FHG.Flag) :
    expW (F.r^(3/2:ℝ)) * (c.thin l Λ).total e = ({c with Fl := l} : Arena).total e := by
  unfold total val
  rw [← mul_assoc]
  congr 1
  change expW _ * expW (owed Λ c.G + load l) = expW c.cost
  rw [FH.P84R.expW_add,k,h]
  congr 1
  unfold load
  rw [List.map_cons,List.sum_cons]
  ring

theorem flag_test (h : c.Fl = F::l) :
    c.total none = ({c with Fl := l} : Arena).total (some F) := by
  unfold total val base
  congr 2
  funext t
  rw [h]
  simp only [probes,List.map_cons,List.prod_cons,test,mul_one]
  rw [mul_comm]

/-- INPUT 1 in the setting of the full induction -/
def Final (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld) (d J : ℕ)
    (ε Cs C4 rm D R : ℝ) : Prop :=
  ∀ c : Arena, World c M X q μ m g k y d J ε Cs C4 rm D R → c.Fl = [] → ∀ e B,
    (∀ Q, ∀ p : Opened c (c.mark e) D Q, (cutTo p [] q.Λ).total none ≤ B) →
    c.Exit none (c.mark e) D B

theorem eighths (B : ℝ≥0∞) : (1/8)*B + (1/8)*B ≤ B := by
  rw [← add_mul]
  refine mul_le_of_le_one_left' ?_
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_of_le_mul (by norm_num)

theorem world_empty (h : World c M X q μ m g k y d J ε Cs C4 rm D R) (f : c.Fl = [])
    (z : c.G.E = 0) : c.total none = FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
  have e := empty c.A.live z
  have k₀ : c.cost = 0 := by rw [h.cost,owed,z,f]; simp [load]
  unfold total val base
  have f : (fun t => probes c.A c.L c.P c.H c.Fl t * c.test none t) = fun _ => 1 := by
    funext t
    rw [f]
    simp [probes,test]
  rw [k₀,f,e,FH.P84R.expW_zero,one_mul]
  rfl

/-- (G18) for the actual rank, CONDITIONAL on `Final` and `ScreenAt`. -/
theorem world_all (loc : ∀ u, D ≤ u → u ≤ R → Loc7 actual M X q Clow C' μ m k y g u)
    (l₁ : 1024 ≤ D) (l₂ : (X.X.P₀.B:ℝ) ≤ D) (l₃ : D ≤ R) (l₄ : (X.X.P₀.B:ℝ) ≤ q.r₀)
    (l₅ : D ≤ X.X.P₀.K*q.r₀) (l₆ : X.X.P₀.K*rm ≤ R) (l₇ : R = (d:ℝ)/8)
    (range : Range (prm M X q μ m) g y (M.pref X q μ k y g) d J)
    (scr : ScreenAt (prm M X q μ m) (Hof g) g y (M.pref X q μ k y g) q.Λ d J
      (500 + baseCost X.X.P₀.τ + 3))
    (term : Final M X q μ m g k y d J ε Cs C4 rm D R) :
    ∀ c : Arena, World c M X q μ m g k y d J ε Cs C4 rm D R →
      c.total none ≤ FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
  intro c h
  induction nf : c.Fl.length using Nat.strong_induction_on generalizing c with
  | _ nf flagIH =>
  induction n : c.G.E using Nat.strong_induction_on generalizing c with
  | _ n edgeIH =>
  have K₁ : (256:ℝ) ≤ X.X.P₀.K := by exact_mod_cast h.adm.x.kk.2.1
  have pK : (c.P.K:ℝ) = X.X.P₀.K := by rw [h.eP]; rfl
  have pB : (c.P.B:ℝ) = X.X.P₀.B := by rw [h.eP]; rfl
  have K2 : 2 ≤ (c.P.K:ℝ) := by rw [pK]; linarith
  have dR : R = (c.d:ℝ)/8 := by rw [h.ed]; exact l₇
  have top (l : List FHG.Flag) (x : V3) (v : ℝ) (dx : FH.P84R.Dom c.d c.J x)
      (hv : v ≤ R) (e : R < c.P.K*v) :
      ({c with Fl := l} : Arena).total (some (fresh x v)) ≤
        (1/8)*FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
    refine screened (c:={c with Fl := l}) (Λ:=q.Λ) (C₁:=500) (C:=500+baseCost X.X.P₀.τ+3)
      ?_ ?_ ?_ ?_ dx ?_ (dR ▸ hv)
    · change ScreenAt c.P c.H c.g c.y c.Φ q.Λ c.d c.J _
      rw [h.eP,h.eH,h.eg,h.ey,h.eΦ,h.ed,h.eJ]; exact scr
    · change Range c.P c.g c.y c.Φ c.d c.J
      rw [h.eP,h.eg,h.ey,h.eΦ,h.ed,h.eJ]; exact range
    · change c.cost ≤ _
      rw [h.cost]
      exact add_le_add le_rfl (load_total h.flags (by linarith [h.r₀]) h.rm h.per)
    · change 500 + baseCost c.P.τ + 3 ≤ _
      rw [h.eP]; exact le_rfl
    · change (c.d:ℝ)/(8*c.P.K) ≤ v
      rw [div_le_iff₀ (by linarith)]
      rw [dR] at e
      linarith
  rcases hf : c.Fl with _|⟨F,l⟩
  · rcases Nat.eq_zero_or_pos c.G.E with z|z
    · exact (world_empty h hf z).le
    let e : Fin c.G.E := ⟨0,z⟩
    have next : ∀ u Q, ∀ p : Opened c (c.mark e) u Q, ∀ Fo : List FHG.Flag, Fo.Sublist c.Fl →
        (cutTo p Fo q.Λ).total none ≤ FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
      intro u Q p Fo s
      rw [hf,List.sublist_nil] at s
      subst s
      exact edgeIH _ (n ▸ edges_drop p (mark_full e p)) _
        (h.next p (hf ▸ List.Sublist.refl _)) (by rw [← nf,hf]; rfl) rfl
    have reg := regular h loc (mark_dom e) (by rw [hf]; simp) fun u Q _ _ p => next u Q p
    obtain ⟨v,_,b,s,t⟩ := clearing_edge h.meas K2 reg l₁ (by rw [pB]; exact l₂) l₃
      (term c h hf e _ fun Q p => next D Q p [] (hf ▸ List.Sublist.refl _))
    have w := top [] _ v (mark_dom e) b s
    rw [← hf] at w
    exact t.trans ((add_le_add_left w _).trans (eighths _))
  have sub : l.Sublist c.Fl := hf ▸ List.sublist_cons_self F l
  have mem : F ∈ c.Fl := hf ▸ List.mem_cons_self
  have h' := h.thin sub
  have sc := h.flags.scale F mem
  have K0 : (0:ℝ) ≤ X.X.P₀.K := by linarith
  have reg : (c.thin l q.Λ).Regular F.x D R (FHG.Zper c.P c.g c.y c.Φ c.d c.J) :=
    regular h' loc (h.flags.dom F mem)
      (apart_head (hf ▸ h.flags) (by linarith [h.r₀])) fun u Q _ _ p Fo s =>
        flagIH _ (by
          rw [← nf,hf]
          exact Nat.lt_succ_of_le s.length_le) (cutTo p Fo q.Λ) (h'.next p s) rfl
  obtain ⟨v,_,b,s,t⟩ := clearing_flag (c:=c.thin l q.Λ) h.meas K2 reg F rfl
    (h.flags.law F mem) (by change (c.P.B:ℝ) ≤ _; rw [pB]; exact l₄.trans sc.1) l₁
    (by change D ≤ (c.P.K:ℝ)*_; rw [pK]; exact l₅.trans (mul_le_mul_of_nonneg_left sc.1 K0))
    (by change (c.P.K:ℝ)*_ ≤ R; rw [pK]; exact (mul_le_mul_of_nonneg_left sc.2 K0).trans l₆)
  rw [pull_flag hf q.Λ h.cost,pull_flag hf q.Λ h.cost,← flag_test hf] at t
  exact t.trans ((add_le_add_left (top l _ v (h.flags.dom F mem) b s) _).trans (eighths _))

#print axioms world_all
end Arena
#print axioms load_total
end P84T
