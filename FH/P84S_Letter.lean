/-
Letters under a site permutation that may turn bonds round, and under
time reversal. Turning a bond exchanges its two ends, so the direction
bit of every hop on it is flipped. Taking adjoints also flips it.
-/
import FH.CT_Matrix
import FH.CY_ZWeight
open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
noncomputable section
namespace FH.P84S

/-- A site permutation with its action on bonds; `sw` marks reversed bonds. -/
structure Fold (s : FHG.Shape) where
  e : s.V ≃ s.V
  link : Bd s → Bd s
  sw : Bd s → Bool
  axis : ∀ b, (link b).1.2 = b.1.2
  lo : ∀ b, bfs (link b) = if sw b then e (bsn b) else e (bfs b)
  hi : ∀ b, bsn (link b) = if sw b then e (bfs b) else e (bsn b)

section letters
variable {s : FHG.Shape} (k : Bd s → Bd s) (w : Bd s → Bool) (e : s.V → s.V) (z : Bool)

def atomMap (a : At s) : At s := (k a.1,a.2.1,xor (w a.1) a.2.2)
def atomPair (p : At s × At s) : At s × At s := (atomMap k w p.1,atomMap k w p.2)

def relet : Lt s → Lt s
  | .inl a => .inl (atomMap k w a)
  | .inr (.inl p) => .inr (.inl (atomPair k w p))
  | .inr (.inr (.inl b)) => .inr (.inr (.inl (k b)))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inr (.inl (k p.1,xor (w p.1) p.2))))
  | .inr (.inr (.inr (.inr (.inl p)))) =>
      .inr (.inr (.inr (.inr (.inl (k p.1,xor (w p.1) p.2)))))
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) =>
      .inr (.inr (.inr (.inr (.inr (.inl (e p.1,xor z p.2))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inl
        (atomMap k w p.1,p.2.1.map (atomMap k w),p.2.2.map (atomPair k w))))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))) =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr
        (atomPair k w p.1,p.2.map (atomPair k w))))))))

theorem relet_skew (l : Lt s) : (relet k w e z l).skew = l.skew := by
  rcases l with a|p|b|p|p|p|p|p <;> rfl

theorem relet_deg (l : Lt s) : (relet k w e z l).deg = l.deg := by
  rcases l with a|p|b|p|p|p|p|p <;> simp [Lt.deg,relet]

theorem relet_src (l : Lt s) :
    (relet k w e z l).src = if z then -l.src else l.src := by
  rcases l with a|p|b|p|p|⟨x,c⟩|p|p <;> cases z <;> first
    | rfl
    | (cases c <;> rfl)

theorem relet_twice (hk : ∀ b, k (k b) = b) (hw : ∀ b, w (k b) = w b)
    (he : ∀ x, e (e x) = x) (l : Lt s) :
    relet k w e z (relet k w e z l) = l := by
  have a : ∀ a : At s, atomMap k w (atomMap k w a) = a := by
    rintro ⟨b,c,d⟩; simp [atomMap,hk,hw]
  have p : ∀ p, atomPair k w (atomPair k w p) = p := fun p => Prod.ext (a _) (a _)
  have la : ∀ l : List (At s), (l.map (atomMap k w)).map (atomMap k w) = l := fun l => by
    rw [List.map_map]; exact (List.map_congr_left (g:=id) fun x _ => a x).trans (List.map_id _)
  have lp : ∀ l : List (At s × At s), (l.map (atomPair k w)).map (atomPair k w) = l := fun l => by
    rw [List.map_map]; exact (List.map_congr_left (g:=id) fun x _ => p x).trans (List.map_id _)
  rcases l with q|q|b|⟨q,c⟩|⟨q,c⟩|⟨x,c⟩|q|q <;> simp only [relet,a,p,la,lp,hk,hw,he] <;> simp
end letters

theorem hop_symm (r : ℝ) (i j : ZMod 4) : Tm r i j = Tm r j i := by
  have a : (j = i + 2) ↔ (i = j + 2) := by revert i j; decide
  unfold Tm
  simp only [a,eq_comm (a:=j) (b:=i)]

/-! ### Spatial action -/
namespace Fold
variable {s : FHG.Shape} (f : Fold s) {D : Local}
abbrev atm := atomMap f.link f.sw
abbrev atp := atomPair f.link f.sw
abbrev letM := relet f.link f.sw f.e false
abbrev R := FH.CY.GT.fermion f.e

def total : Frame s.V s.V where
  X := Finset.univ
  Y := Finset.univ
  u := f.e
  v := f.e.symm
  forth _ _ := Finset.mem_univ _
  back _ _ := Finset.mem_univ _
  vu _ _ := f.e.symm_apply_apply _
  uv _ _ := f.e.apply_symm_apply _

theorem lift : Lift f.total (ord s) (ord s) f.R := by
  constructor
  · intro x _ y _ i j
    exact (FH.CY.GT.cOp_cross (ord_inj s) f.e x i).inter.star.mul
      (FH.CY.GT.cOp_cross (ord_inj s) f.e y j).inter
  · intro x _ O hO
    exact (FH.CY.GT.even_cross (ord s) f.e x hO).inter

theorem ends_img (b : Bd s) : Xe s (f.link b) = (Xe s b).image f.e := by
  unfold Xe
  rw [f.lo,f.hi,Finset.image_insert,Finset.image_singleton]
  cases f.sw b <;> simp [Finset.pair_comm]

structure Moves (A B : As s) : Prop where
  img : B.1 = A.1.image f.e
  op : IT f.R A.2 B.2

variable {f} {A B C E : As s}
theorem Moves.bracket (h : f.Moves A B) (g : f.Moves C E) :
    f.Moves (br s A C) (br s B E) := by
  have dis : Disjoint B.1 E.1 ↔ Disjoint A.1 C.1 := by
    rw [h.img,g.img,Finset.disjoint_image f.e.injective]
  unfold br
  refine ⟨by dsimp only; rw [Finset.image_union,h.img,g.img],?_⟩
  dsimp only
  simp only [dis]
  split
  · exact IT.zero
  · exact (h.op.mul g.op).sub (g.op.mul h.op)

theorem Moves.fold {ι : Type} (q : ι → ι) (M : ι → As s) (L : List ι)
    (h : f.Moves A B) (g : ∀ p, f.Moves (M p) (M (q p))) :
    f.Moves (L.foldl (fun C p => br s (M p) C) A)
      ((L.map q).foldl (fun C p => br s (M p) C) B) := by
  induction L generalizing A B with
  | nil => exact h
  | cons p l ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    exact ih ((g _).bracket h)

section
variable (hD : D.Good)
include hD
theorem px (X : Finset s.V) : IT f.R (D.PX X) (D.PX (X.image f.e)) :=
  f.lift.PX hD (Finset.subset_univ X)
theorem qx (X : Finset s.V) : IT f.R (D.QX X) (D.QX (X.image f.e)) :=
  f.lift.QX hD (Finset.subset_univ X)

theorem Moves.SX (g : f.Moves A B) :
    IT f.R (D.SX (ord s) A.1 A.2) (D.SX (ord s) B.1 B.2) := by
  rw [g.img]
  have m := f.lift.RX (D := D) (Finset.subset_univ A.1)
  have n := px (f:=f) hD A.1
  exact ((m.mul g.op).mul n).sub ((n.mul g.op).mul m)

theorem Moves.off (g : f.Moves A B) :
    IT f.R (D.offX A.1 A.2) (D.offX B.1 B.2) := by
  rw [g.img]
  have m := px (f:=f) hD A.1
  have n := qx (f:=f) hD A.1
  exact ((m.mul g.op).mul n).add ((n.mul g.op).mul m)

theorem Moves.sand (g : f.Moves A B) :
    IT f.R (D.QX A.1 * A.2 * D.QX A.1) (D.QX B.1 * B.2 * D.QX B.1) := by
  rw [g.img]
  have p := qx (f:=f) hD A.1
  exact (p.mul g.op).mul p
end

theorem hop (a : At s) : f.Moves (XA s a,Wh D s a) (XA s (f.atm a),Wh D s (f.atm a)) := by
  refine ⟨f.ends_img a.1,?_⟩
  obtain ⟨b,σ,δ⟩ := a
  have H : ∀ x y i j, IT f.R ((cOp (ord s) x i)ᴴ * cOp (ord s) y j)
      ((cOp (ord s) (f.e x) i)ᴴ * cOp (ord s) (f.e y) j) := fun x y i j =>
    f.lift.hop x (Finset.mem_univ _) y (Finset.mem_univ _) i j
  unfold Wh atm atomMap
  dsimp only
  apply IT.neg
  cases hs : f.sw b
  · refine IT.sum fun i _ => IT.sum fun j _ => IT.smul ?_ _
    rw [f.lo,f.hi]
    simp only [hs,Bool.false_eq_true,if_false,Bool.false_xor]
    cases δ
    · exact (H _ _ _ _).star
    · exact H _ _ _ _
  · conv in ∑ i : ZMod 4, ∑ j : ZMod 4, (Tm D.r i j : ℂ) • _ => rw [Finset.sum_comm]
    refine IT.sum fun j _ => IT.sum fun i _ => ?_
    rw [hop_symm]
    refine IT.smul ?_ _
    rw [f.lo,f.hi]
    simp only [hs,if_true,Bool.true_xor]
    cases δ
    · simpa only [Bool.false_eq_true,if_false,Bool.not_false,if_true,conjTranspose_mul,
        conjTranspose_conjTranspose] using H (bsn b) (bfs b) (j,σ) (i,σ)
    · simpa only [Bool.false_eq_true,if_false,Bool.not_true,if_true,conjTranspose_mul,
        conjTranspose_conjTranspose] using H (bfs b) (bsn b) (i,σ) (j,σ)

variable (hD : D.Good)
include hD
theorem gen (a : At s) : f.Moves (XA s a,SA D s a) (XA s (f.atm a),SA D s (f.atm a)) := by
  unfold SA
  have aux := (hop (f:=f) (D:=D) a).SX hD
  dsimp only at aux
  exact ⟨f.ends_img a.1,aux⟩

theorem second (p : At s × At s) :
    f.Moves (A2h D s p.1 p.2) (A2h D s (f.atm p.1) (f.atm p.2)) := by
  have l := hop (f:=f) (D:=D) p.2
  exact (gen hD p.1).bracket ⟨l.img,l.op.sub ((l.off hD).smul _)⟩

theorem gen2 (p : At s × At s) : f.Moves (S2h D s p) (S2h D s (f.atp p)) :=
  let l := second (f:=f) hD p
  ⟨l.img,l.SX hD⟩

theorem nested (h : f.Moves A B) (l : List (At s)) (m : List (At s × At s)) :
    f.Moves (nst D s A l m) (nst D s B (l.map f.atm) (m.map f.atp)) :=
  (h.fold f.atm (fun a => (XA s a,SA D s a)) l (gen hD)).fold f.atp (S2h D s) m (gen2 hD)

theorem first_series (a : At s) (l : List (At s)) (m : List (At s × At s)) :
    f.Moves (ser1 D s a l m) (ser1 D s (f.atm a) (l.map f.atm) (m.map f.atp)) := by
  have w := hop (f:=f) (D:=D) a
  have init : f.Moves
      (XA s a, Wh D s a - ((l.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a))
      (XA s (f.atm a), Wh D s (f.atm a) - ((l.length + 1 : ℕ) : ℂ)⁻¹ •
        D.offX (XA s (f.atm a)) (Wh D s (f.atm a))) :=
    ⟨w.img,w.op.sub ((w.off hD).smul _)⟩
  have c := nested hD init l m
  simp only [ser1,List.length_map]
  exact ⟨c.img,c.op.smul _⟩

theorem second_series (p : At s × At s) (m : List (At s × At s)) :
    f.Moves (ser2 D s p m) (ser2 D s (f.atp p) (m.map f.atp)) := by
  have w := second (f:=f) hD p
  let A := A2h D s p.1 p.2
  let B := A2h D s (f.atm p.1) (f.atm p.2)
  have init : f.Moves (A.1,D.offX A.1 A.2) (B.1,D.offX B.1 B.2) := ⟨w.img,w.off hD⟩
  have c := nested hD init [] m
  simp only [ser2,List.length_map,atp,atomPair]
  exact ⟨c.img,c.op.smul _⟩

theorem double_q (X : Finset s.V) :
    IT (f.R ⊗ₖ f.R) (QQ' D s X) (QQ' D s (X.image f.e)) :=
  IT.one.sub ((px hD X).left.mul (px hD X).right)

theorem pairing (x : s.V) : IT f.R (D.bF x) (D.bF (f.e x)) :=
  f.lift.emb x (Finset.mem_univ _) _ (ev_kb hD false true)

omit hD in
theorem cross_star (x y : s.V) : (Cxy D x y)ᴴ = Cxy D y x := by
  have c : ∀ A B : M1 s, l1 A * l2 B = l2 B * l1 A := fun A B => by
    unfold l1 l2
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]
  have s1 : ∀ A : M1 s, (l1 A)ᴴ = l1 Aᴴ := fun A => by
    unfold l1; rw [conjTranspose_kronecker,conjTranspose_one]
  have s2 : ∀ A : M1 s, (l2 A)ᴴ = l2 Aᴴ := fun A => by
    unfold l2; rw [conjTranspose_kronecker,conjTranspose_one]
  unfold Cxy
  simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,s1,s2]
  rw [← c,c,add_comm]

theorem exchange (b : Bd s) (δ : Bool) :
    IT f.R (let h := (D.bF (bsn b))ᴴ * D.bF (bfs b); if δ then h else hᴴ)
      (let h := (D.bF (bsn (f.link b)))ᴴ * D.bF (bfs (f.link b));
        if xor (f.sw b) δ then h else hᴴ) := by
  have u := pairing (f:=f) hD (bsn b)
  have v := pairing (f:=f) hD (bfs b)
  rw [f.lo,f.hi]
  revert u v
  generalize D.bF (bsn b) = A
  generalize D.bF (bfs b) = B
  cases f.sw b <;>
    simp only [if_true,Bool.false_eq_true,if_false,Bool.false_xor,Bool.true_xor]
  all_goals
    generalize D.bF (f.e (bsn b)) = A'
    generalize D.bF (f.e (bfs b)) = B'
    intro u v
    cases δ <;> simp only [if_true,Bool.false_eq_true,if_false,Bool.not_true,
      Bool.not_false,conjTranspose_mul,conjTranspose_conjTranspose]
  · exact v.star.mul u
  · exact u.star.mul v
  · exact v.star.mul u
  · exact u.star.mul v

/-- The operators; a turned crossed letter acquires a sign. -/
theorem matrix (ε : ℝ) (hor : Bool) (l : Lt s) :
    (f.letM l).X D = (l.X D).image f.e ∧
    (l.skew = false → IT (f.R ⊗ₖ f.R) (l.mat D ε hor) ((f.letM l).mat D ε hor)) ∧
    (IT (f.R ⊗ₖ f.R) (l.mat D ε hor) ((f.letM l).mat D ε hor) ∨
     IT (f.R ⊗ₖ f.R) (l.mat D ε hor) (-((f.letM l).mat D ε hor))) := by
  have pack : ∀ {A B : M2 s} {Q : Prop}, IT (f.R ⊗ₖ f.R) A B →
      (Q → IT (f.R ⊗ₖ f.R) A B) ∧ (IT (f.R ⊗ₖ f.R) A B ∨ IT (f.R ⊗ₖ f.R) A (-B)) :=
    fun h => ⟨fun _ => h,.inl h⟩
  rcases l with a|p|b|⟨b,δ⟩|⟨b,δ⟩|⟨x,δ⟩|p|p
  · have w := hop (f:=f) (D:=D) a
    refine ⟨w.img,pack ?_⟩
    simp only [relet,Lt.mat,tw2]
    exact (w.sand hD).two.smul _
  · have w := second (f:=f) hD p
    refine ⟨w.img,pack ?_⟩
    simp only [relet,Lt.mat,tw2,atomPair]
    exact (w.sand hD).two.smul _
  · refine ⟨f.ends_img b,pack ?_⟩
    have p := qx (f:=f) hD (Xe s b)
    rw [← f.ends_img b] at p
    have q : ∀ x : s.V, IT f.R (qq x) (qq (f.e x)) := fun x =>
      f.lift.emb x (Finset.mem_univ _) _ (ev_diag _)
    have m : IT f.R ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs b) + qq (bsn b)))
        ((D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (bfs (f.link b)) + qq (bsn (f.link b)))) := by
      rw [f.lo,f.hi]
      refine (IT.one.smul _).add (IT.smul ?_ _)
      cases f.sw b
      · exact (q _).add (q _)
      · simp only [if_true]; rw [add_comm (qq (f.e (bsn b)))]; exact (q _).add (q _)
    simp only [relet,Lt.mat,tw2]
    exact ((p.mul m).mul p).two.smul _
  · refine ⟨f.ends_img b,pack ?_⟩
    have p := px (f:=f) hD (Xe s b)
    rw [← f.ends_img b] at p
    have go : ∀ {A B : M1 s}, IT f.R A B → IT (f.R ⊗ₖ f.R)
        ((1/2:ℂ) • (l1 A * (1 - l2 (D.PX (Xe s b))) + l2 A * (1 - l1 (D.PX (Xe s b)))))
        ((1/2:ℂ) • (l1 B * (1 - l2 (D.PX (Xe s (f.link b)))) +
          l2 B * (1 - l1 (D.PX (Xe s (f.link b)))))) := fun E =>
      ((E.left.mul (IT.one.sub p.right)).add (E.right.mul (IT.one.sub p.left))).smul _
    simp only [relet,Lt.mat]
    refine go ?_
    exact exchange hD b δ
  · refine ⟨f.ends_img b,fun h => (by cases h),?_⟩
    have p := double_q (f:=f) hD (Xe s b)
    rw [← f.ends_img b] at p
    have cr : ∀ x y : s.V, IT (f.R ⊗ₖ f.R) (Cxy D x y) (Cxy D (f.e x) (f.e y)) := fun x y =>
      let u := pairing (f:=f) hD x
      let v := pairing (f:=f) hD y
      (u.left.star.mul v.right).add (u.right.star.mul v.left)
    simp only [relet,Lt.mat,f.axis]
    by_cases ha : b.1.2 = hor
    · simp only [ha,if_true]
      rw [f.lo,f.hi]
      cases f.sw b
      · left
        cases δ
        · exact (p.mul (cr _ _).star.neg).mul p
        · exact (p.mul (cr _ _)).mul p
      · right
        rw [← neg_mul,← mul_neg]
        cases δ <;>
          simp only [if_true,Bool.false_eq_true,if_false,Bool.true_xor,Bool.not_true,
            Bool.not_false,cross_star,neg_neg]
        · exact (p.mul (cr _ _).neg).mul p
        · exact (p.mul (cr _ _)).mul p
    · simp only [ha,if_false]
      exact .inl IT.zero
  · refine ⟨(Finset.image_singleton _ _).symm,pack ?_⟩
    have p := double_q (f:=f) hD {x}
    rw [Finset.image_singleton] at p
    have m := pairing (f:=f) hD x
    simp only [relet,Lt.mat,tw2,Bool.false_xor]
    split
    · exact (p.mul m.star.two).mul p
    · exact (p.mul m.two).mul p
  · have w := first_series (f:=f) hD p.1 p.2.1 p.2.2
    refine ⟨w.img,pack ?_⟩
    simp only [relet,Lt.mat,List.length_map,tw2]
    split
    · exact w.op.two.smul _
    · exact IT.zero
  · have w := second_series (f:=f) hD p.1 p.2
    refine ⟨w.img,pack ?_⟩
    simp only [relet,Lt.mat,List.length_map,tw2]
    split
    · exact IT.zero
    · exact w.op.two.smul _

end Fold
end FH.P84S
#print axioms FH.P84S.relet_twice
#print axioms FH.P84S.Fold.hop
#print axioms FH.P84S.Fold.matrix
