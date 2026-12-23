import Mathlib

namespace PrimeExponentPresentation

variable {E H G : Type*} [Group E] [Group H] [Group G]

theorem maps_agree_on_commutator_of_central_kernel (p : H →* G)
    (central : p.ker ≤ Subgroup.center H) (f g : E →* H)
    (same : p.comp f = p.comp g) {x : E} (inComm : x ∈ commutator E) :
    f x = g x := by
  have difference (u : E) : f u * (g u)⁻¹ ∈ Subgroup.center H := by
    apply central
    have evaluated : p (f u) = p (g u) := DFunLike.congr_fun same u
    exact MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, evaluated, mul_inv_cancel])
  let delta : E →* Subgroup.center H :=
    { toFun := fun u => ⟨f u * (g u)⁻¹, difference u⟩
      map_one' := by ext; simp
      map_mul' := fun u v => by
        apply Subtype.ext
        change f (u * v) * (g (u * v))⁻¹ =
          (f u * (g u)⁻¹) * (f v * (g v)⁻¹)
        rw [map_mul, map_mul]
        have reorder : (g u)⁻¹ * (f v * (g v)⁻¹) =
            (f v * (g v)⁻¹) * (g u)⁻¹ :=
          Subgroup.mem_center_iff.mp (difference v) _
        calc
          _ = f u * ((f v * (g v)⁻¹) * (g u)⁻¹) := by group
          _ = _ := by rw [← reorder]; group }
  have killed := Abelianization.commutator_subset_ker delta inComm
  have equation : f x * (g x)⁻¹ = 1 :=
    congrArg (fun z : Subgroup.center H => (z : H)) (MonoidHom.mem_ker.mp killed)
  exact mul_inv_eq_one.mp equation

theorem perfect_central_lifts_unique [Group.IsPerfect E] (p : H →* G)
    (central : p.ker ≤ Subgroup.center H) (f g : E →* H)
    (same : p.comp f = p.comp g) : f = g := by
  ext x
  exact maps_agree_on_commutator_of_central_kernel p central f g same Group.IsPerfect.mem_commutator

theorem composite_kernel_centralizes_commutator (f : E →* H) (p : H →* G)
    (fCentral : f.ker ≤ Subgroup.center E) (pCentral : p.ker ≤ Subgroup.center H)
    {u x : E} (hu : u ∈ (p.comp f).ker) (hx : x ∈ commutator E) : Commute u x := by
  have fU : f u ∈ Subgroup.center H := pCentral (show f u ∈ p.ker from hu)
  let inner : E →* E := (MulAut.conj u).toMonoidHom
  have same : f.comp inner = f.comp (MonoidHom.id E) := by
    ext v
    change f (u * v * u⁻¹) = f v
    rw [map_mul, map_mul, map_inv, ← Subgroup.mem_center_iff.mp fU (f v),
      mul_assoc, mul_inv_cancel, mul_one]
  have fixed := maps_agree_on_commutator_of_central_kernel f fCentral inner (MonoidHom.id E) same hx
  change u * x * u⁻¹ = x at fixed
  unfold Commute SemiconjBy
  calc
    u * x = (u * x * u⁻¹) * u := by group
    _ = x * u := by rw [fixed]

theorem commutator_gives_central_surjection [Group.IsPerfect H]
    (f : E →* H) (p : H →* G) (fSurj : Function.Surjective f) (pSurj : Function.Surjective p)
    (fCentral : f.ker ≤ Subgroup.center E) (pCentral : p.ker ≤ Subgroup.center H) :
    Function.Surjective ((p.comp f).comp (commutator E).subtype) ∧
      ((p.comp f).comp (commutator E).subtype).ker ≤ Subgroup.center (commutator E) := by
  constructor
  · intro z
    obtain ⟨h, rfl⟩ := pSurj z
    have belongs : h ∈ (commutator E).map f := by
      rw [map_commutator_of_surjective fSurj]
      exact Group.IsPerfect.mem_commutator
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp belongs
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    exact (composite_kernel_centralizes_commutator f p fCentral pCentral hu x.property).symm.eq

theorem commutator_isPerfect_of_central_surjection [Group.IsPerfect H]
    (f : E →* H) (surjective : Function.Surjective f)
    (central : f.ker ≤ Subgroup.center E) : Group.IsPerfect (commutator E) := by
  have map_top : (commutator E).map f = ⊤ := by
    rw [map_commutator_of_surjective surjective, Group.IsPerfect.commutator_eq_top]
  have join_kernel : commutator E ⊔ f.ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, map_top, Subgroup.comap_top]
  have join_center : commutator E ⊔ Subgroup.center E = ⊤ := by
    apply top_unique
    rw [← join_kernel]
    exact sup_le_sup_left central _
  apply Subgroup.isPerfect_iff.mpr
  calc
    ⁅commutator E, commutator E⁆ =
        ⁅commutator E ⊔ Subgroup.center E, commutator E ⊔ Subgroup.center E⁆ := by
      rw [Subgroup.commutator_sup_right, Subgroup.commutator_center_left, sup_bot_eq,
        Subgroup.commutator_sup_left, Subgroup.commutator_center_right, sup_bot_eq]
    _ = commutator E := by rw [join_center, commutator_def]

end PrimeExponentPresentation

#print axioms PrimeExponentPresentation.maps_agree_on_commutator_of_central_kernel
#print axioms PrimeExponentPresentation.perfect_central_lifts_unique
#print axioms PrimeExponentPresentation.composite_kernel_centralizes_commutator

#print axioms PrimeExponentPresentation.commutator_gives_central_surjection
#print axioms PrimeExponentPresentation.commutator_isPerfect_of_central_surjection
