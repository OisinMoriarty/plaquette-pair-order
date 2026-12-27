/-
Reverse one path at a time, after a local bijection of sites. Spatial copies never enter RevSafe.
-/
import FH.P84A_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

theorem flip_injective (j : ℤ) : Function.Injective (flipCell j) := by
  intro x y h
  have r := congrArg Prod.fst h
  refine Prod.ext r ?_
  have t := congrArg Prod.snd h
  simp only [flipCell] at t
  omega

theorem flip_diameter (j : ℤ) (X : Finset Cell) : cdiam (flipSupport j X) = cdiam X := by
  change cdiam (X.image (flipCell j)) = _
  unfold cdiam
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl (fun x _ => ?_)
  simp only [Function.comp]
  rw [Finset.sup_image]
  refine Finset.sup_congr rfl (fun y _ => ?_)
  simp only [Function.comp,cdist,flipCell]
  omega

theorem flip_contained (j d X) :
    contained d (j-b) (j-a) (flipSupport j X) ↔ contained d a b X := by
  unfold contained
  rw [flip_diameter]
  change (X.image (flipCell j)).Nonempty ∧ _ ∧ (∀ z ∈ X.image (flipCell j), _) ↔ _
  simp only [Finset.image_nonempty,Finset.forall_mem_image,flipCell]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun z _ => ?_))
  omega

theorem flip_sites (j : ℤ) (X : Finset Cell) :
    (flipSupport j X).image Prod.fst = X.image Prod.fst := by
  change (X.image (flipCell j)).image Prod.fst = _
  rw [Finset.image_image]
  rfl

theorem flip_share (j : ℤ) (d : ℕ) (X : Finset Cell) :
    share d (flipSupport j X) = share d X := by
  change share d (X.image (flipCell j)) = _
  have he : (X.image (flipCell j)).filter (fun z => z.1 ∈ sites d) =
      (X.filter (fun z => z.1 ∈ sites d)).image (flipCell j) := by
    ext z
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hs⟩
      exact ⟨x,⟨hx,hs⟩,rfl⟩
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hs⟩
  simp only [share,he,Finset.card_image_of_injective _ (flip_injective j)]

theorem path_map (p : PathOk l w y) (e : Site ≃ Site) :
    PathOk (l.map (R3.tmap e 0)) (fun x => w (e.symm x)) (fun x => y (e.symm x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [List.pairwise_map,R3.tmap] using p.strict
  · intro q hq i
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hq
    simpa [R3.tmap] using p.nint _ hr i
  · intro q hq x
    obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hq
    obtain ⟨v,rfl⟩ := e.surjective x
    change ((r.us.map (R3.umap e)).filter _).reverse = _
    rw [R4.filt_map,← List.map_reverse,p.thin _ hr]
    exact (R4.filt_map _ _ _).symm
  · rw [R3.run_map,p.run]
    rfl

theorem back_map (l : List Timed) (e : Site ≃ Site) (j : ℤ) :
    (back j l).map (R3.tmap e 0) = back j (l.map (R3.tmap e 0)) := by
  simp [back,List.map_reverse,List.map_map,Function.comp_def,R3.tmap,act,Unit1.flip,R3.umap]

theorem flip_term (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (p : PathOk l w y) (j : ℤ) (d : ℕ) (X : Finset Cell) :
    Φ (flipSupport j X) (localH d (flipSupport j X) ⟨y,back j l⟩) [] =
      Φ X (localH d X ⟨w,l⟩) [] := by
  unfold localH R3.hmap
  rw [flip_sites,back_map]
  exact (path_map p _).potential hΦ ch _ _

theorem flip_energy (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (p : PathOk l w y) (j : ℤ) (d : ℕ) (a b : ℤ) :
    energy Φ d (j-b) (j-a) ⟨y,back j l⟩ = energy Φ d a b ⟨w,l⟩ := by
  unfold energy
  rw [← (flipSupport j).tsum_eq (contribution Φ d (j-b) (j-a) ⟨y,back j l⟩)]
  refine tsum_congr fun X => ?_
  simp only [contribution,flip_contained,flip_share,flip_term hΦ ch p]

theorem flip_occ (p : PathOk l w y) (j : ℤ) (d : ℕ) (a b : ℤ) :
    occ d (j-b) (j-a) y (back j l) = occ d a b w l := by
  unfold occ
  rw [Int.cast_sub, Int.cast_sub, ← intervalIntegral.integral_comp_sub_left]
  refine intervalIntegral.integral_congr_ae ?_
  have h : ∀ᵐ (t : ℝ), t ∉ (l.map Timed.t).toFinset := by
    rw [ae_iff]
    simpa using (l.map Timed.t).toFinset.finite_toSet.measure_zero (μ:=volume)
  filter_upwards [h] with t ht _
  have g : ∀ q ∈ l, q.t ≠ t := fun q hq e =>
    ht (List.mem_toFinset.2 (List.mem_map.2 ⟨q,hq,e⟩))
  rw [p.word j t g]

#print axioms path_map
#print axioms flip_term
#print axioms flip_energy
#print axioms flip_occ
end FH.P84A
