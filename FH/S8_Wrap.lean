/-
FH.S8_Wrap. Fill the lower and upper time layers and four
spatial strips. The center retains its full partition function.
-/
import FH.S8_Join0
import FH.S8_Seams
import FH.S8_Congr
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.HX.Cu FH.QG

structure Frame (Q V D U W : Box) (B : Fin 4 → Box) (s b : ℝ) : Prop where
  out : Rows Q V (fun _ : Unit => U)
  mid : Rows V D (pair W B)
  d : Thin s b D
  u : Thin s b U
  strips : ∀ i, Thin s b (B i)
  szv : Sized s V
  szd : Sized s D
  szu : Sized s U
  szw : Sized s W
  szb : ∀ i, Sized s (B i)

def frameC (τ b M : ℝ) := 6*slabC τ b M + 8*144

variable {Q V D U W : Box} {B : Fin 4 → Box} {L : List Action} {s b M x : ℝ}
    {S : State} {Ha : ℝ≥0∞} {w w' : Word} {e : Ext}

theorem central {a a' : Word} {g : ℝ} (hp : PotOk S.P S.Φ) (h : clip W L = [])
    (aw : ∀ y ∈ W.sites, a y = w y) (bw : ∀ y ∈ W.sites, a' y = w' y)
    (hu : lower x (Zg S g .open_ W (bare w w'))) :
    lower x (Zg S g .open_ W (slice W L a a')) := by
  have eq : slice W L a a' = bare a a' := by rw [slice,h];rfl
  rw [eq,zg_congr g hp W (lam':=bare w w') aw bw (by simp [bare]) (by simp [bare]) (by intros;rfl)]
  exact hu

set_option maxHeartbeats 900000 in
theorem Frame.lower (f : Frame Q V D U W B s b)
    (r : Regular S M) (hb : 0 ≤ b) (hl : R7.Lg S.P.τ S.P.σ s) (ha : Ha ≠ ⊤)
    (c : Schedule S.P s L) (s0 : Safe S.P s L Q.t0) (s1 : Safe S.P s L Q.t1)
    (sa : Safe S.P s L W.t0) (sb : Safe S.P s L W.t1)
    {u v : Word} (live : Live Q ⟨u,v,L⟩) (he : e.ok Q ⟨u,v,L⟩)
    (par : netParity Q ⟨u,v,L⟩ = 0) (pw : parity W.sites w = parity W.sites w')
    (empty : clip W (clip V L) = [])
    (hu : FH.lower x (Zg S (gOf Ha) .open_ W (bare w w'))) :
    FH.lower (x - frameC S.P.τ b M * br12 S.P Ha s) (Zg S (gOf Ha) e Q ⟨u,v,L⟩) := by
  obtain ⟨a,a',aw,bw,pd,pm⟩ := f.mid.seams (fun i => (f.strips i).card_one) u w w' (clip V L) pw empty
  have ds : D.t1 = W.t0 := (f.mid.high none).1.symm
  have vs : V.t1 = W.t1 := (f.mid.high none).2.symm
  have co : Clean Q V.t1 L := clean live (List.Sublist.refl L) (t:=V.t1) (by rw [vs];exact sb : Safe S.P s L V.t1)
  have cm : Clean V D.t1 (clip V L) := clean (live_clip V L u a') (clip_sub V L)
    (by rw [ds];exact sa : Safe S.P s L D.t1)
  have pv : netParity V (slice V L u a') = 0 := by
    change netParity V ⟨u,a',clip V L⟩ = 0
    rw [f.mid.conserve cm u a' a,pd,Finset.sum_eq_zero (fun i _ => pm i),add_zero]
  have pu : netParity U (slice U L a' v) = 0 := by
    rw [f.out.conserve co u v a',pv,zero_add] at par
    simpa using par
  let A := -(slabC S.P.τ b M * br12 S.P Ha s)
  have hz := (R7.gOf_mem Ha).1
  have d : FH.lower A (Zg S (gOf Ha) .open_ D (slice D (clip V L) u a)) :=
    slab r hb hl ha f.d c ((clip_sub D _).trans (clip_sub V _))
      (by rw [f.mid.fromQ,f.out.fromQ];exact s0) (by rw [ds];exact sa)
      (live_clip _ _ _ _) pd
  have top : FH.lower A (Zg S (gOf Ha) .open_ U (slice U L a' v)) :=
    slab r hb hl ha f.u c (clip_sub U _)
      (by rw [(f.out.high ()).1,vs];exact sb) (by rw [(f.out.high ()).2];exact s1)
      (live_clip _ _ _ _) pu
  have low := f.mid.join (e:=.open_) (w:=a) (u:=u) (v:=a') hz r cm trivial f.szd
    (by rintro (_|i);exact f.szw;exact f.szb i)
    (x:=pair x (fun _ => A)) d (by
      rintro (_|i)
      · exact central r.pot empty aw bw hu
      · have st : (B i).t0 = D.t1 := (f.mid.high (some i)).1
        have en : (B i).t1 = V.t1 := (f.mid.high (some i)).2
        exact slab r hb hl ha (f.strips i) c ((clip_sub (B i) _).trans (clip_sub V _))
          (by rw [pair,st,ds];exact sa) (by rw [pair,en,vs];exact sb) (live_clip _ _ _ _) (pm (some i)))
  have m := f.out.join (w:=a') hz r co he f.szv (fun _ => f.szu)
    (x:=fun _ => A) low (fun _ => top)
  apply lower_mono _ m
  rw [Fintype.sum_option]
  simp only [pair,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_option,
    Fintype.card_fin,Fintype.card_unit,frameC,A]
  push_cast
  linarith only [br_le S.P Ha (show 1 ≤ s by linarith [hl.s3])]

#print axioms Frame.lower
end FH.S8
