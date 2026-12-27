/-
The original unmodified recursion reads only the letters and free events,
conditional on the ordinary input and the earlier LCrS. The veto part
uses the same support argument as FH.R6_Fj.
-/
import FH.Weak_Read
import FH.Plus_Data
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Weak
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.HI FH.AR FH.R6.CN
open FH.CN (spn_lokS)
section fj
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool)
local notation "𝐘" => Ysy b ε hor d
lemma veto_reads {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hf : foot 1 J θ ⊆ Z) {ω ω' : HB d J} (h : ag (SZr d J Z) ω ω') (v : veto b ε hor d J ω.1 θ) : veto b ε hor d J ω'.1 θ := by
  refine ⟨fun i x m s => ?_, fun x t t0 tJ hs => ?_⟩
  · by_contra c
    have ht := ω'.2.tm i
    have hc := cell_of b ε hor hf ht.1.le ht.2 c
    have a := (h.1 x _ ht.1 ht.2 hc).2 (ω'.1.1.2.2 i) m (by
      unfold tu at s; rw [Option.isSome_map] at s
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 s
      exact ⟨u, List.mem_of_find?_eq_some hu, by simpa using List.find?_some hu⟩)
    obtain ⟨i', e⟩ := List.mem_ofFn.1 (a.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
    have e1 : ω.1.2 i' = ω'.1.2 i := congrArg Prod.fst e
    have e2 : ω.1.1.2.2 i' = ω'.1.1.2.2 i := congrArg Prod.snd e
    exact c (by rw [← e1]; exact v.1 i' x (by rw [e2]; exact m) (by rw [e2]; exact s))
  · rw [← (h.1 x t t0 tJ (cell_of b ε hor hf t0.le tJ hs)).1]; exact v.2 x t t0 tJ hs
open Classical in
theorem f_reads (P : Params) (κ : ℝ) (Z : Finset (Sl d × Fin J)) {ω ω' : HB d J} (h : ag (SZr d J Z) ω ω') (θ : (𝐘).Ω) (y : C.Fld) :
    (if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω.1 θ y else 0) = if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω'.1 θ y else 0 := by
  split_ifs with c
  · unfold f0; congr 1
    exact if_congr ⟨veto_reads b ε hor c.2.2 h, veto_reads b ε hor c.2.2 (ag.symm' h)⟩ rfl rfl
  · rfl
end fj


variable {s : Data} {k : ℕ}

def Start (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g ag s.c c5 s.q.R₀ ∧
    In5 (M:=s.M d J hor) (mGB d J) ag s.c (s.c.lam s.q.R₀ 0) 14 (s.initial d J hor)

set_option maxHeartbeats 800000 in
theorem start {hor : Bool} (h : s.Base d J hor) : Start s d J hor := by
  obtain ⟨m,i⟩ := h
  refine ⟨⟨m.rate,m.crude,m.geo,m.bgeo,m.balg,m.bconn,m.den,m.ms,locC _ _ _,m.gx,lxC _ _ _,m.mx⟩,
    ⟨?_,i.flag,i.size,i.B⟩⟩
  intro Z
  have hz := i.ok Z
  refine ⟨hz.conn,hz.m1,hz.prob,hz.inside,hz.res,hz.dis,hz.A0,hz.tri,?_,hz.mm⟩
  obtain ⟨gd,hg,hf,ha⟩ := hz.gd
  refine ⟨gd,hg,hf,?_⟩
  intro θ ht f hF
  refine ⟨?_,(ha θ ht f hF).2⟩
  intro p q y hs
  exact f_reads s.b s.q.ε hor s.P s.c.κ Z.1 hs.1 θ.1 y

theorem prior (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, s.Good j) :
    CN.Pre5 (mGB d J) (Spn (s.initial d J hor)) ag (thin s.c (s.A + 1)) s.q.R₀ k
      (s.S d J hor k).1 (s.S d J hor k).2 := by
  obtain ⟨md,hI⟩ := start (hv.base k d J hor hp)
  exact hv.ready _ hv.hA _ _ _ _ _ _ _ md (spn_ok _ fun a => (hI.ok a).conn.1) hI
    (spn_lokS _ hI.flag) k
    (fun j hj => le_min (hp.lower hv hj.le).hd (hp.lower hv hj.le).hJ)
    (fun j hj => prev j hj d J hor (hp.lower hv hj.le))

theorem reads (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, s.Good j) (a : (s.S d J hor k).1.ι) {ω ω' : HB d J}
    (h : ag ((s.S d J hor k).1.sup a) ω ω') (G : Finset (MkB d J)) (y : C.Fld) :
    (s.S d J hor k).1.val a ω G y = (s.S d J hor k).1.val a ω' G y :=
  ((prior hv hp hor prev).pot a).2.2.1 (ω,G) (ω',G) y ⟨h,rfl⟩

end FH.RiskH.Weak
#print axioms FH.RiskH.Weak.reads
