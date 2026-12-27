/-
Time reversal of a letter is its adjoint, up to the sign of a crossed
letter. Commutator series keep their order because their generators are
anti-Hermitian. The combined statement includes the spatial action.
-/
import FH.P84S_Letter
import FH.P_Geo
import FH.R6_Re
open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
noncomputable section
namespace FH.P84S

section adjoint
variable {s : FHG.Shape} {D : Local}

def star1 (A : As s) : As s := (A.1,A.2ᴴ)
def anti1 (A : As s) : As s := (A.1,-A.2ᴴ)

theorem br_star (A B : As s) : br s (anti1 A) (star1 B) = star1 (br s A B) := by
  unfold br anti1 star1
  dsimp only
  split
  · rw [conjTranspose_zero]
  · rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,neg_mul,mul_neg]
    congr 1; abel

theorem two_star (A : M1 s) : (two A)ᴴ = two Aᴴ := by
  unfold two l1 l2
  rw [conjTranspose_add,conjTranspose_kronecker,conjTranspose_kronecker,conjTranspose_one]

theorem sand_star (X : Finset s.V) (A : M1 s) :
    (D.QX X * A * D.QX X)ᴴ = D.QX X * Aᴴ * D.QX X := by
  have q : (D.QX X : M1 s)ᴴ = D.QX X := QX_herm D X
  rw [conjTranspose_mul,conjTranspose_mul,q,mul_assoc]

abbrev flipAt (s : FHG.Shape) := atomMap (s:=s) id (fun _ => true)
abbrev flipPair (s : FHG.Shape) := atomPair (s:=s) id (fun _ => true)
abbrev flipL (s : FHG.Shape) := relet (s:=s) id (fun _ => true) id true

theorem hop_flip (a : At s) : Wh D s (flipAt s a) = (Wh D s a)ᴴ := by
  obtain ⟨b,σ,δ⟩ := a
  unfold Wh flipAt atomMap
  dsimp only [id]
  rw [conjTranspose_neg,conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]
  congr 1
  cases δ
  · simp
  · simp

theorem gen_flip (a : At s) : (XA s (flipAt s a),SA D s (flipAt s a)) =
    anti1 (XA s a,SA D s a) := by
  unfold anti1 SA
  dsimp only
  rw [SX_star,neg_neg,hop_flip]
  rfl

theorem second_flip (p : At s × At s) :
    A2h D s (flipAt s p.1) (flipAt s p.2) = star1 (A2h D s p.1 p.2) := by
  unfold A2h
  rw [gen_flip,← br_star]
  congr 1
  unfold star1
  dsimp only
  rw [conjTranspose_sub,conjTranspose_smul,offX_star,hop_flip]
  have h : star (1/2:ℂ) = 1/2 := by simp
  rw [h]
  rfl

theorem gen2_flip (p : At s × At s) : S2h D s (flipPair s p) = anti1 (S2h D s p) := by
  unfold S2h
  dsimp only [flipPair,atomPair]
  rw [second_flip]
  unfold star1 anti1
  dsimp only
  rw [SX_star,neg_neg]

theorem fold_star {ι : Type} (q : ι → ι) (M : ι → As s) (h : ∀ a, M (q a) = anti1 (M a))
    (l : List ι) (A : As s) :
    (l.map q).foldl (fun C p => br s (M p) C) (star1 A) =
      star1 (l.foldl (fun C p => br s (M p) C) A) := by
  induction l generalizing A with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,h,br_star,ih]

theorem nested_flip (A : As s) (l : List (At s)) (m : List (At s × At s)) :
    nst D s (star1 A) (l.map (flipAt s)) (m.map (flipPair s)) = star1 (nst D s A l m) := by
  unfold nst
  rw [fold_star (flipAt s) (fun a => (XA s a,SA D s a)) gen_flip,
    fold_star (flipPair s) (S2h D s) gen2_flip]

theorem inv_star (n : ℕ) : star ((n:ℂ)⁻¹) = (n:ℂ)⁻¹ := by simp

theorem ser1_flip (a : At s) (l : List (At s)) (m : List (At s × At s)) :
    ser1 D s (flipAt s a) (l.map (flipAt s)) (m.map (flipPair s)) =
      star1 (ser1 D s a l m) := by
  have i : (XA s (flipAt s a),Wh D s (flipAt s a) - ((l.length + 1 : ℕ) : ℂ)⁻¹ •
      D.offX (XA s (flipAt s a)) (Wh D s (flipAt s a))) =
      star1 (XA s a,Wh D s a - ((l.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) := by
    unfold star1
    dsimp only
    rw [conjTranspose_sub,conjTranspose_smul,offX_star,hop_flip,inv_star]
    rfl
  unfold ser1
  dsimp only
  rw [List.length_map,List.length_map,i,nested_flip]
  unfold star1
  dsimp only
  rw [conjTranspose_smul,inv_star]

theorem ser2_flip (p : At s × At s) (m : List (At s × At s)) :
    ser2 D s (flipPair s p) (m.map (flipPair s)) = star1 (ser2 D s p m) := by
  have i : ∀ A : As s, ((star1 A).1,D.offX (star1 A).1 (star1 A).2) =
      star1 (A.1,D.offX A.1 A.2) := fun A => by
    unfold star1
    dsimp only
    rw [offX_star]
  have n : ∀ A : As s, nst D s (star1 A) [] (m.map (flipPair s)) = star1 (nst D s A [] m) :=
    fun A => nested_flip A [] m
  unfold ser2
  dsimp only [flipPair,atomPair]
  rw [second_flip,List.length_map]
  generalize A2h D s p.1 p.2 = A
  rw [i,n]
  generalize nst D s (A.1,D.offX A.1 A.2) [] m = B
  unfold star1
  dsimp only
  rw [conjTranspose_smul,star_neg,inv_star]

theorem scaled (c : ℂ) (hc : star c = c) (A : M1 s) : (c • two A)ᴴ = c • two Aᴴ := by
  rw [conjTranspose_smul,two_star,hc]

theorem fst_star {A B : As s} (h : A = star1 B) : A.1 = B.1 := by rw [h]; rfl

theorem coef_star (a c : ℝ) (n : ℕ) : star (-(a:ℂ) * (c:ℂ)^n) = -(a:ℂ) * (c:ℂ)^n := by
  rw [Complex.star_def,map_mul,map_neg,map_pow,Complex.conj_ofReal,Complex.conj_ofReal]

theorem flip_matrix (ε : ℝ) (hor : Bool) (l : Lt s) :
    (flipL s l).X D = l.X D ∧
    (flipL s l).mat D ε hor = (if l.skew then (-1:ℂ) else 1) • (l.mat D ε hor)ᴴ := by
  have real : ∀ r : ℝ, star (r:ℂ) = r := Complex.conj_ofReal
  have p1 : ∀ X : Finset s.V, (D.PX X : M1 s)ᴴ = D.PX X := fun X => PX_herm D X
  have s1 : ∀ A : M1 s, (l1 A)ᴴ = l1 Aᴴ := fun A => by
    unfold l1; rw [conjTranspose_kronecker,conjTranspose_one]
  have s2 : ∀ A : M1 s, (l2 A)ᴴ = l2 Aᴴ := fun A => by
    unfold l2; rw [conjTranspose_kronecker,conjTranspose_one]
  have com : ∀ A B : M1 s, l1 A * l2 B = l2 B * l1 A := fun A B => by
    unfold l1 l2
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]
  have qq2 : ∀ X : Finset s.V, (QQ' D s X)ᴴ = QQ' D s X := fun X => by
    unfold QQ' PP
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,s1,s2,p1,com]
  have qh : ∀ x : s.V, (qq x : M1 s)ᴴ = qq x := fun x => by
    unfold qq
    rw [emb_star]
    congr 1
    ext i j
    simp only [conjTranspose_apply,diagonal_apply,eq_comm (a:=j)]
    split <;> rename_i h
    · subst h; simp
    · simp
  rcases l with a|p|b|⟨b,δ⟩|⟨b,δ⟩|⟨x,δ⟩|p|p
  · refine ⟨rfl,?_⟩
    simp only [relet,Lt.mat,Lt.skew,tw2,Bool.false_eq_true,if_false,one_smul]
    rw [hop_flip,scaled _ (by simp),sand_star]
    rfl
  · have h := second_flip (D:=D) p
    refine ⟨fst_star h,?_⟩
    simp only [relet,Lt.mat,Lt.skew,tw2,Bool.false_eq_true,if_false,one_smul,atomPair]
    rw [scaled _ (by simp),sand_star]
    generalize A2h D s p.1 p.2 = A at h ⊢
    change A2h D s (atomMap id (fun _ => true) p.1) (atomMap id (fun _ => true) p.2) = _ at h
    rw [h]
    rfl
  · refine ⟨rfl,?_⟩
    simp only [relet,Lt.mat,Lt.skew,tw2,Bool.false_eq_true,if_false,one_smul,id]
    have e : ((D.v0 : ℂ) • (1 : M1 s) + (D.f : ℂ) • (qq (bfs b) + qq (bsn b)))ᴴ =
        (D.v0 : ℂ) • (1 : M1 s) + (D.f : ℂ) • (qq (bfs b) + qq (bsn b)) := by
      rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,
        conjTranspose_add,qh,qh,real,real]
    rw [scaled _ (by simp),sand_star,e]
  · refine ⟨rfl,?_⟩
    simp only [relet,Lt.mat,Lt.skew,Bool.false_eq_true,if_false,one_smul,id]
    have h2 : star (1/2:ℂ) = 1/2 := by simp
    have go : ∀ A : M1 s, ((1/2:ℂ) • (l1 A * (1 - l2 (D.PX (Xe s b))) +
        l2 A * (1 - l1 (D.PX (Xe s b)))))ᴴ =
        (1/2:ℂ) • (l1 Aᴴ * (1 - l2 (D.PX (Xe s b))) + l2 Aᴴ * (1 - l1 (D.PX (Xe s b)))) := fun A => by
      rw [conjTranspose_smul,h2,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,
        conjTranspose_sub,conjTranspose_sub,conjTranspose_one,s1,s2,s1,s2,p1]
      congr 2
      · rw [sub_mul,mul_sub,one_mul,mul_one,com]
      · rw [sub_mul,mul_sub,one_mul,mul_one,com]
    rw [go]
    cases δ
    · simp
    · simp
  · refine ⟨rfl,?_⟩
    simp only [relet,Lt.mat,Lt.skew,if_true,id]
    split
    · rw [conjTranspose_mul,conjTranspose_mul,qq2,← mul_assoc,neg_smul,one_smul,
        ← neg_mul,← mul_neg]
      congr 2
      cases δ <;> simp
    · simp
  · refine ⟨rfl,?_⟩
    simp only [relet,Lt.mat,Lt.skew,Bool.false_eq_true,if_false,one_smul,tw2,id]
    rw [conjTranspose_mul,conjTranspose_mul,qq2,two_star,← mul_assoc]
    congr 2
    cases δ <;> simp
  · have h := ser1_flip (D:=D) p.1 p.2.1 p.2.2
    refine ⟨fst_star h,?_⟩
    simp only [relet,Lt.mat,Lt.skew,Bool.false_eq_true,if_false,one_smul,tw2,List.length_map]
    split
    · rw [scaled _ (coef_star _ _ _),h]
      rfl
    · exact conjTranspose_zero.symm
  · have h := ser2_flip (D:=D) p.1 p.2
    refine ⟨fst_star h,?_⟩
    simp only [relet,Lt.mat,Lt.skew,Bool.false_eq_true,if_false,one_smul,tw2,List.length_map]
    split
    · exact conjTranspose_zero.symm
    · rw [scaled _ (coef_star _ _ _),h]
      rfl
end adjoint

end FH.P84S
#print axioms FH.P84S.flip_matrix
