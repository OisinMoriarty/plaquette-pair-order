/-
Matrix entries of a letter after a motion. A turned clock exchanges the
incoming and outgoing labels. Reality of the entries removes the adjoint.
The only signs left are those of the two endpoint configurations.
-/
import FH.P84S_Reverse
import FH.P84S_Motion
import FH.CT_Bonds
open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC FH.CY.GT Matrix
open scoped Kronecker
noncomputable section
namespace FH.P84S

namespace Fold
variable {s : FHG.Shape} (f : Fold s) (z : Bool) {D : Local} {b : SBas D}
    {ε : ℝ} {hor : Bool} {l : Lt s}

def turn (l : Lt s) : Lt s := relet f.link (fun b => xor (f.sw b) z) f.e z l

theorem turn_split (l : Lt s) : f.turn z l = if z then flipL s (f.letM l) else f.letM l := by
  cases z
  · simp only [turn,Bool.xor_false,Bool.false_eq_true,if_false,letM]
  have a : ∀ a : At s, atomMap id (fun _ => true) (atomMap f.link f.sw a) =
      atomMap f.link (fun b => xor (f.sw b) true) a := by
    rintro ⟨b,c,d⟩
    simp only [atomMap,id]
    cases f.sw b <;> cases d <;> rfl
  have p : ∀ p : At s × At s, atomPair id (fun _ => true) (atomPair f.link f.sw p) =
      atomPair f.link (fun b => xor (f.sw b) true) p := fun p => Prod.ext (a _) (a _)
  have la : atomMap id (fun _ => true) ∘ atomMap f.link f.sw =
      atomMap f.link (fun b => xor (f.sw b) true) := funext a
  have lp : atomPair id (fun _ => true) ∘ atomPair f.link f.sw =
      atomPair f.link (fun b => xor (f.sw b) true) := funext p
  have x3 : ∀ w δ : Bool, xor true (xor w δ) = xor (xor w true) δ := by decide
  simp only [if_true]
  rcases l with q|q|q|q|q|q|q|q <;>
    simp only [turn,flipL,letM,relet,a,p,List.map_map,la,lp,x3,id,Bool.false_xor]

theorem turn_skew : (f.turn z l).skew = l.skew := relet_skew _ _ _ _ _
theorem turn_deg : (f.turn z l).deg = l.deg := relet_deg _ _ _ _ _

theorem turn_X : (f.turn z l).X D = (l.X D).image f.e := by
  rw [turn_split]
  split
  · exact (flip_matrix (D:=D) 1 true _).1.trans (letM_X f)
  · exact letM_X f
where
  letM_X (f : Fold s) : (f.letM l).X D = (l.X D).image f.e := by
    have a : ∀ a : At s, XA s (f.atm a) = (XA s a).image f.e := fun a => f.ends_img a.1
    have a2 : ∀ p : At s × At s, (A2h D s (f.atm p.1) (f.atm p.2)).1 =
        (A2h D s p.1 p.2).1.image f.e := fun p => by
      unfold A2h br; dsimp only; rw [a,a,Finset.image_union]
    have fo : ∀ {ι : Type} (q : ι → ι) (M : ι → As s) (_ : ∀ p, (M (q p)).1 = (M p).1.image f.e)
        (L : List ι) (A B : As s), B.1 = A.1.image f.e →
        ((L.map q).foldl (fun C p => br s (M p) C) B).1 =
          (L.foldl (fun C p => br s (M p) C) A).1.image f.e := by
      intro ι q M hM L
      induction L with
      | nil => exact fun _ _ h => h
      | cons p L ih =>
        intro A B h
        rw [List.map_cons,List.foldl_cons,List.foldl_cons]
        refine ih _ _ ?_
        unfold br; dsimp only; rw [hM,h,Finset.image_union]
    have ne : ∀ (L : List (At s)) (M : List (At s × At s)) (A B : As s), B.1 = A.1.image f.e →
        (nst D s B (L.map f.atm) (M.map f.atp)).1 = (nst D s A L M).1.image f.e := by
      intro L M A B h
      exact fo f.atp (S2h D s) a2 M _ _ (fo f.atm (fun a => (XA s a,SA D s a)) a L _ _ h)
    rcases l with q|q|q|q|q|q|q|q
    · exact a q
    · exact a2 q
    · exact f.ends_img q
    · exact f.ends_img q.1
    · exact f.ends_img q.1
    · exact (Finset.image_singleton _ _).symm
    · exact ne _ _ _ _ (a _)
    · exact ne [] _ _ _ (a2 _)

theorem entry (hD : D.Good) (β α : s.V → b.Λ) :
    (l.skew = false →
      sit b s ((f.turn z l).mat D ε hor) (relocate f.e β) (relocate f.e α) =
        AR.sg (supportSign b f.e β + supportSign b f.e α) *
          (if z then sit b s (l.mat D ε hor) α β else sit b s (l.mat D ε hor) β α)) ∧
    ‖sit b s ((f.turn z l).mat D ε hor) (relocate f.e β) (relocate f.e α)‖ =
      ‖if z then sit b s (l.mat D ε hor) α β else sit b s (l.mat D ε hor) β α‖ := by
  obtain ⟨-,h,g⟩ := f.matrix hD ε hor l
  rw [show f.R ⊗ₖ f.R = signMat (double f.e) (joint f.e) from double_sign f.e] at h g
  have val : ∀ x : ZMod 2, ‖AR.sg x‖ = 1 := AR.norm_sg
  have neg : ∀ A : M2 s, sit b s (-A) = -sit b s A := fun A => by
    unfold sit; rw [Matrix.mul_neg,Matrix.neg_mul]
  have key : ∀ β α, ‖sit b s ((f.letM l).mat D ε hor) (relocate f.e β) (relocate f.e α)‖ =
      ‖sit b s (l.mat D ε hor) β α‖ := by
    intro β α
    rcases g with g|g
    · rw [sit_move (crosses_of_it g),norm_mul,val,one_mul]
    · have k := sit_move (crosses_of_it g) b β α
      rw [neg] at k
      have k := congrArg norm k
      rwa [Matrix.neg_apply,norm_neg,norm_mul,val,one_mul] at k
  have flip : ∀ (q : Lt s) (β α : s.V → b.Λ), sit b s ((flipL s q).mat D ε hor) β α =
      (if q.skew then (-1:ℂ) else 1) * sit b s (q.mat D ε hor) α β := by
    intro q β α
    rw [(flip_matrix ε hor q).2]
    have e : sit b s ((q.mat D ε hor)ᴴ) = (sit b s (q.mat D ε hor))ᴴ := by
      unfold sit
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
      exact (Matrix.mul_assoc _ _ _)
    have e2 : ∀ (c : ℂ) (A : M2 s), sit b s (c • A) = c • sit b s A := fun c A => by
      unfold sit; rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [e2,Matrix.smul_apply,smul_eq_mul,e,conjTranspose_apply,
      R6.sit_re b (R6.mat_r hD ε hor q)]
  rw [turn_split]
  cases z
  · simp only [Bool.false_eq_true,if_false]
    exact ⟨fun k => sit_move (crosses_of_it (h k)) b β α,key β α⟩
  · simp only [if_true]
    constructor
    · intro k
      rw [flip,show (f.letM l).skew = false from (relet_skew _ _ _ _ _).trans k]
      simp only [Bool.false_eq_true,if_false,one_mul]
      rw [sit_move (crosses_of_it (h k)),add_comm]
    · rw [flip,norm_mul,key]
      split <;> simp
end Fold

namespace Motion
variable (m : Motion) {n : ℕ} [NeZero n]

def pick (k : Bool) : Sign := if k then m.x else m.y
def plE : Pl n ≃ Pl n := ⟨m.pl,m.pl,m.pl_pl,m.pl_pl⟩

def bond (b : Bd (FHG.tor n)) : Bd (FHG.tor n) :=
  CT.link (d:=n) (if (m.pick b.1.2).rev then m.pl (d:=n) (bsn b) else m.pl (d:=n) (bfs b)) b.1.2

theorem next (x : Pl n) (k : Bool) : bsn (CT.link (d:=n) x k) =
    if k then ((tj n ((x.1.val:ℤ)+1),x.2) : Pl n) else (x.1,tj n ((x.2.val:ℤ)+1)) := by
  cases k
  · rw [CT.step_false]
    exact Prod.ext (CT.tj_plain _) rfl
  · rw [CT.step_true]
    exact Prod.ext rfl (CT.tj_plain _)

theorem slot_next (σ : Sign) (i : Fin n) :
    tj n (((if σ.rev then σ.slot 0 (tj n ((i.val:ℤ)+1)) else σ.slot 0 i : Fin n).val : ℤ)+1) =
      if σ.rev then σ.slot 0 i else σ.slot 0 (tj n ((i.val:ℤ)+1)) := by
  rw [σ.slot_succ,σ.slot_low 0 i]
  cases σ.rev <;> simp

theorem bond_end (b : Bd (FHG.tor n)) :
    bsn (m.bond b) = if (m.pick b.1.2).rev then m.pl (d:=n) (bfs b) else m.pl (d:=n) (bsn b) := by
  obtain ⟨⟨x,k⟩,hb⟩ := b
  change bsn (CT.link (d:=n) (if (m.pick k).rev then m.pl (d:=n) (bsn (CT.link (d:=n) x k))
      else m.pl (d:=n) x) k) = if (m.pick k).rev then m.pl (d:=n) x
        else m.pl (d:=n) (bsn (CT.link (d:=n) x k))
  rw [next,next]
  cases k
  · have h := slot_next m.y (n:=n) x.2
    simp only [pick,Bool.false_eq_true,if_false,pl]
    cases e : m.y.rev <;> rw [e] at h <;>
      simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;> exact Prod.ext rfl h
  · have h := slot_next m.x (n:=n) x.1
    simp only [pick,if_true,pl]
    cases e : m.x.rev <;> rw [e] at h <;>
      simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;> exact Prod.ext h rfl

def fold (m : Motion) (n : ℕ) [NeZero n] : Fold (FHG.tor n) where
  e := m.plE (n:=n)
  link := m.bond
  sw b := (m.pick b.1.2).rev
  axis _ := rfl
  lo _ := rfl
  hi := m.bond_end

theorem bond_twice (b : Bd (FHG.tor n)) : m.bond (m.bond b) = b := by
  change CT.link (d:=n) (if (m.pick b.1.2).rev then m.pl (d:=n) (bsn (m.bond b))
    else m.pl (d:=n) (bfs (m.bond b))) b.1.2 = b
  rw [m.bond_end]
  change CT.link (d:=n) (if (m.pick b.1.2).rev then _ else m.pl (d:=n) (if _ then _ else _)) _ = _
  split
  · rw [m.pl_pl]; rfl
  · rw [m.pl_pl]; rfl

def letter (l : Lt (FHG.tor n)) : Lt (FHG.tor n) := (m.fold n).turn m.t.rev l

@[simp] theorem letter_twice (l : Lt (FHG.tor n)) : m.letter (m.letter l) = l :=
  relet_twice m.bond (fun b => xor (m.pick b.1.2).rev m.t.rev) (m.pl (d:=n)) m.t.rev
    m.bond_twice (fun _ => rfl) (m.pl_pl (d:=n)) l

theorem letter_src (l : Lt (FHG.tor n)) : (m.letter l).src = if m.t.rev then -l.src else l.src :=
  relet_src _ _ _ _ l
end Motion
end FH.P84S
#print axioms FH.P84S.Fold.entry
#print axioms FH.P84S.Motion.bond_end
#print axioms FH.P84S.Motion.letter_twice
