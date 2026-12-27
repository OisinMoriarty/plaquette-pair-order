/-
The lift of a regular exterior fits the record at the two faces of the box, and
a filling of the record agrees with the regular history outside the box.
-/
import FH.Clip_Lift
import FH.Clip_Valid
import FH.Cut_Good
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RiskH.Clip
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.TT
open FH.RiskH.Bridge FH.RiskH.Marked
open FH.HX.Cu (So' alx chron_so)
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {V : CbB d J} {e : ExB d J} {G G₁ : Finset (MkB d J)} {P : Params} {g : ℝ}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}

theorem frame_sorted (V : CbB d J) (ω : Hs d) : So' Timed.t (frame V ω).acts := by
  have h : So' Timed.t (liftW J ω).acts := chron_so _
  exact List.pairwise_map.2 (h.imp fun q => add_le_add_right q _)

theorem frame_legal (hd : 2 ≤ d) (V : CbB d J) (ω : HB d J) (cl : cls J ω.1) :
    ∃ v, run (frame V ω.1).acts (frame V ω.1).w = some v := by
  have r := tape_reads ω.1
  have n := (r.good hd ω.2 (tape_bound ω.1)).nice (by omega) (r.all_chains hd ω.2 cl)
  obtain ⟨v,hv⟩ := (FH.R4.run_some_iff _ _).2 n.rn
  refine ⟨fun x => v (x.1-(space d V.1).1,x.2-(space d V.1).2),?_⟩
  change run ((liftW J ω.1).acts.map (tsh _ _)) (fun x => (liftW J ω.1).w (x.1 - _,x.2 - _)) = _
  rw [run_shift]
  exact congrArg (Option.map _) hv

/-- the word of the lift on the closed box -/
theorem frame_word (hd : 2 ≤ d) (V : CbB d J) (ω : HB d J) (cl : cls J ω.1) {x : Site}
    (hx : x ∈ V.1.sites) {t : ℝ} (ht : V.1.t0 ≤ t ∧ t ≤ V.1.t1) :
    wordAt (frame V ω.1).w (frame V ω.1).acts t x = vl ω.1 (tp d x) (md J t) := by
  have a := (tape_reads ω.1).lifted_word hd ω.2 cl (tape_bound ω.1) (chart (V:=V) hx) (axis V t ht)
  have b := wordAt_shift (space d V.1) (time J V.1) (liftW J ω.1) (t-time J V.1) (center d V.1 x)
  have c : ((center d V.1 x).1+(space d V.1).1,(center d V.1 x).2+(space d V.1).2) = x := by
    unfold center; exact Prod.ext (by simp) (by simp)
  rw [c,sub_add_cancel] at b
  rw [proj,period] at a
  exact b.trans a

theorem vm_vl {ω : Hs d} {s : ℝ} (h : ∀ i, ω.2 i ≠ s) (x : Pl d) : vm ω x s = vl ω x s := by
  have q : ∀ i, ω.2 i < s ↔ ω.2 i ≤ s := fun i => ⟨le_of_lt,fun p => p.lt_of_ne (h i)⟩
  unfold vm vl
  simp only [q]

theorem top_word {ω : HB d J} (cl : cls J ω.1) {t : ℝ} (h : ∀ z, (md J t,z) ∉ acs ω.1)
    (x : Pl d) : vm ω.1 x (mdR J t) = vl ω.1 x (md J t) := by
  have p := md_pos (J:=J) t
  have r := mdR_pos (J:=J) t
  obtain ⟨k,hk⟩ := md_ex (J:=J) t
  obtain ⟨l,hl⟩ := mdR_ex (J:=J) t
  rcases r.2.lt_or_eq with q|q
  · have e : mdR J t = md J t := (md_uniq (k:=l) r.1.le q hl).symm
    rw [e]
    exact vm_vl (s:=md J t) (fun i hi => h (ω.1.1.2.2 i) (hi ▸ mem_acs'.2 ⟨i,rfl⟩)) x
  · have e : md J t = 0 := md_uniq (k:=l-1) le_rfl dpos (by push_cast; linarith)
    rw [q,e,vm_vl (fun i hi => (ω.2.tm i).2.ne hi),cl.2 x]
    exact (vl_none fun j hj => absurd (ω.2.tm j).1 (not_lt.2 hj)).symm

theorem fit (hd : 2 ≤ d) {ω : HB d J} (he : extC V.1 ω.1 G₁ = e)
    (R : FH.RiskH.Sync.Regular V.1 ω) : Fit V.1 (rcB V.1 e) (frame V ω.1) := by
  classical
  have hh : V.1.t0 ≤ V.1.t1 := by unfold Box.t1; linarith [V.1.hlen]
  refine ⟨frame_sorted V ω.1,frame_legal hd V ω R.legal,fun x hx => ?_,fun x hx => ?_⟩
  · rw [frame_word hd V ω R.legal hx ⟨le_rfl,hh⟩,lo e hx,← he]
    exact (if_pos (plain_in hx)).symm
  · rw [frame_word hd V ω R.legal hx ⟨hh,le_rfl⟩,hi e hx,← he]
    refine (top_word R.legal (R.faces _ ?_) (tp d x)).symm.trans (if_pos (plain_in hx)).symm
    simp [FH.RiskH.Rim.slices]

theorem outside {ω : HB d J} (he : extC V.1 ω.1 G₁ = e) (hG : Marked.Interior V.1 G)
    (ht : ts ∈ Ti V.1 J n) {a : ℝ × Ac d} (ha : ¬ inA V.1 J a) :
    a ∈ acs (filled V G e ev w ts) ↔ a ∈ acs ω.1 := by
  rw [filled_mem]
  constructor
  · rintro ((m|m)|m)
    · exact ((ext_acs he).1 m).1
    · exact absurd (adds_in ht m) ha
    · exact absurd (marks_in hG m) ha
  · exact fun m => .inl (.inl ((ext_acs he).2 ⟨m,ha⟩))

theorem same_ext {ω : HB d J} (he : extC V.1 ω.1 G₁ = e) (hG : Marked.Interior V.1 G)
    (ht : ts ∈ Ti V.1 J n) (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) :
    SameE V.1 J (filled V G e ev w ts) ω.1 := by
  classical
  refine ⟨fun a ha => outside he hG ht ha,fun x hx => ?_,fun x hx => ?_⟩
  · have a : e.2.2.1.1.2.1 x = ω.1.1.2.1 x := by rw [← he]; exact if_neg hx
    rw [← a]
    exact if_neg hx
  · rw [(hk.2.1 x hx).2,← he]
    exact if_pos hx

/-! ### supports near the box see only this copy of it -/
theorem near_site (V : CbB d J) {X : Finset Cell} (hm : V.1.meets X) (h1 : 4*cdiam X ≤ d)
    {z : Cell} (hz : z ∈ X) (hi : inS V.1 (tp d z.1)) : z.1 ∈ V.1.sites := by
  obtain ⟨y,hy,hyz⟩ := (inS_iff V.1 _).1 hi
  obtain ⟨z₀,h₀,hs,_⟩ := hm
  obtain ⟨c1,c2,_⟩ := FH.CN.crd hz h₀
  rw [abs_le] at c1 c2
  have e1 : (4*cdiam X:ℤ) ≤ d := by exact_mod_cast h1
  have hL := V.2.2.2.2.2
  have hQ := V.2.1.2.1
  have d0 : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
  obtain ⟨⟨k,a⟩,l,b⟩ := tp_eq.1 hyz
  have hy' := hy
  rw [Box.sites,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico] at hs hy'
  have k0 : k = 0 := by
    by_contra q
    rcases lt_or_gt_of_ne q with q|q
    · have : (d:ℤ)*k ≤ -d := by nlinarith
      omega
    · have : (d:ℤ) ≤ d*k := by nlinarith
      omega
  have l0 : l = 0 := by
    by_contra q
    rcases lt_or_gt_of_ne q with q|q
    · have : (d:ℤ)*l ≤ -d := by nlinarith
      omega
    · have : (d:ℤ) ≤ d*l := by nlinarith
      omega
  have : y = z.1 := Prod.ext (by rw [a,k0]; simp) (by rw [b,l0]; simp)
  rwa [← this]

theorem near_time (V : CbB d J) {X : Finset Cell} (hm : V.1.meets X) (hl : 4*V.1.len ≤ J)
    (h2 : 4*cdiam X ≤ J) (h3 : 4 ≤ J) {z : Cell} (hz : z ∈ X) {t : ℝ} (ht : t ∈ cellTime z.2)
    (hi : inT V.1 J (md J t)) : V.1.t0 < t ∧ t < V.1.t1 := by
  obtain ⟨z₀,h₀,_,s,⟨sa,sb⟩,sc,sd⟩ := hm
  obtain ⟨_,_,c3⟩ := FH.CN.crd hz h₀
  rw [abs_le] at c3
  have q1 : -((cdiam X:ℤ):ℝ) ≤ (z.2:ℝ)-z₀.2 := by exact_mod_cast c3.1
  have q2 : (z.2:ℝ)-z₀.2 ≤ ((cdiam X:ℤ):ℝ) := by exact_mod_cast c3.2
  have e2 : (4*((cdiam X:ℤ):ℝ)) ≤ J := by exact_mod_cast h2
  have e3 : (4:ℝ) ≤ J := by exact_mod_cast h3
  obtain ⟨ta,tb⟩ := ht
  obtain ⟨m,hmd⟩ := md_ex (J:=J) t
  obtain ⟨k,a,b⟩ := (inT_ex V.1 _).1 hi
  rw [hmd] at a b
  have J0 : (0:ℝ) < J := dpos
  have : m+k = 0 := by
    by_contra q
    unfold Box.t1 at b sd
    rcases lt_or_gt_of_ne q with q|q
    · have q : ((m+k:ℤ):ℝ) ≤ -1 := by exact_mod_cast (show m+k ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_left q J0.le
      push_cast at this; linarith
    · have q : (1:ℝ) ≤ ((m+k:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ m+k by omega)
      have := mul_le_mul_of_nonneg_left q J0.le
      push_cast at this; linarith
  have z0 : (J:ℝ)*m + J*k = 0 := by
    have := congrArg (fun i : ℤ => (J:ℝ)*i) this
    push_cast at this; linarith
  constructor <;> linarith

end FH.RiskH.Clip
#print axioms FH.RiskH.Clip.fit
#print axioms FH.RiskH.Clip.same_ext
#print axioms FH.RiskH.Clip.near_time
#print axioms FH.RiskH.Clip.near_site
