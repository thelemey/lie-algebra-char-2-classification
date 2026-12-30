import LieCharTwo.PlaneSquares
import LieCharTwo.PlaneRecognition

namespace LieCharTwo.EvenPlane

open Module FanoDirections PencilTwist FullEight DualAxes PlaneParity

variable {k L : Type*} [Field k] [CharP k 2] [LieRing L] [LieAlgebra k L]
  {T : Frame k L 3} {p : Data T} (z : Axes p) {a : I}

noncomputable def H : alg z := ⟨z.h,part (T := T) (origin z) z.hm⟩
noncomputable def K : alg z := ⟨z.t,part (T := T) (origin z) z.tm⟩

noncomputable def wt (a : I) := (T.X a).comap (alg z).toSubmodule.subtype

theorem mem (n : inside z a) {x : L} (hx : x ∈ T.X a) : x ∈ alg z :=
  part (T := T) n hx

theorem one : inside z z.i := Or.inr (Or.inl rfl)
theorem two : inside z z.j := Or.inr (Or.inr (Or.inl rfl))
theorem three : inside z (z.i+z.j) := Or.inr (Or.inr (Or.inr rfl))

theorem nonzero (n : inside z a) (h : a ≠ 0) : ∃ x ∈ wt z a, x ≠ 0 := by
  obtain ⟨x,hx,g⟩ := FullEight.nonzero p h
  exact ⟨⟨x,mem z n hx⟩,hx,fun e => g (congrArg Subtype.val e)⟩

theorem inclusion : PlaneParity.plus z ≤ T.H ⊔ T.X z.i ⊔ T.X z.j ⊔ T.X (z.i+z.j) := by
  unfold PlaneParity.plus SpecialSizes.piece
  apply iSup_le
  rintro ⟨a,ha⟩
  change T.X a ≤ _
  rcases ha with rfl|rfl|rfl|rfl
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  · exact le_sup_of_le_left le_sup_right
  exact le_sup_right

variable [FiniteDimensional k L]

theorem cover (u : alg z) :
    ∃ a b : k, ∃ x ∈ wt z z.i, ∃ y ∈ wt z z.j, ∃ r ∈ wt z (z.i+z.j),
      u = a • H z + b • K z + x + y + r := by
  obtain ⟨v,hv,r,hr,e⟩ := Submodule.mem_sup.mp (inclusion z u.property)
  obtain ⟨w,hw,y,hy,f⟩ := Submodule.mem_sup.mp hv
  obtain ⟨t,ht,x,hx,g⟩ := Submodule.mem_sup.mp hw
  refine ⟨p.χ z.j t,p.χ z.i t,⟨x,mem z (one z) hx⟩,hx,⟨y,mem z (two z) hy⟩,hy,
    ⟨r,mem z (three z) hr⟩,hr,Subtype.ext ?_⟩
  change (u : L) = p.χ z.j t • z.h + p.χ z.i t • z.t + x + y + r
  rw [← e,← f,← g,add_comm (p.χ z.j t • z.h),← resolve z ht]

theorem diagonal (n : inside z a) (h : a ≠ 0) (v : alg z) (e : (v : L) = root z a)
    (x : alg z) (hx : x ∈ wt z a) (nx : x ≠ 0) : ∃ w : alg z, ⁅w,x⁆ = v := by
  change (x : L) ∈ T.X a at hx
  obtain ⟨y,hy,g⟩ := detect p (PencilLocal.picked h) hx (fun t => nx (Subtype.ext t))
  have b : WeightForm.form z y x ≠ 0 := by
    intro f
    apply g
    rw [WeightForm.bracket z h hx hy,WeightForm.symm,f,zero_smul,map_zero]
  refine ⟨(WeightForm.form z y x)⁻¹ • (⟨y,mem z n hy⟩ : alg z),Subtype.ext ?_⟩
  change ⁅(WeightForm.form z y x)⁻¹ • y,(x : L)⁆ = (v : L)
  rw [e,smul_lie,WeightForm.bracket z h hy hx,inv_smul_smul₀ b]

set_option maxHeartbeats 1400000 in
noncomputable def plane : PlaneModel.Plane k (alg z) where
  H := H z
  K := K z
  X := wt z z.i
  Y := wt z z.j
  Z := wt z (z.i+z.j)
  hx := fun x hx => Subtype.ext (show ⁅z.h,(x : L)⁆ = 0 by rw [p.act _ z.hm z.i x hx,z.ih,zero_smul])
  kx := fun x hx => Subtype.ext (show ⁅z.t,(x : L)⁆ = (x : L) by rw [p.act _ z.tm z.i x hx,z.it,one_smul])
  hy := fun x hx => Subtype.ext (show ⁅z.h,(x : L)⁆ = (x : L) by rw [p.act _ z.hm z.j x hx,z.jh,one_smul])
  ky := fun x hx => Subtype.ext (show ⁅z.t,(x : L)⁆ = 0 by rw [p.act _ z.tm z.j x hx,z.jt,zero_smul])
  hz := fun x hx => Subtype.ext (show ⁅z.h,(x : L)⁆ = (x : L) by
    rw [p.act _ z.hm (z.i+z.j) x hx,p.add _ z.hm,z.ih,z.jh,zero_add,one_smul])
  kz := fun x hx => Subtype.ext (show ⁅z.t,(x : L)⁆ = (x : L) by
    rw [p.act _ z.tm (z.i+z.j) x hx,p.add _ z.tm,z.it,z.jt,add_zero,one_smul])
  hk := Subtype.ext (InvariantEight.abelian p z.hm z.tm)
  nx := nonzero z (one z) z.pair.1
  ny := nonzero z (two z) z.pair.2.1
  nz := nonzero z (three z) (PencilTwist.plus z.pair).1
  dx := diagonal z (one z) z.pair.1 (H z) (DualAxes.first z).symm
  dy := diagonal z (two z) z.pair.2.1 (K z) (DualAxes.second z).symm
  dz := diagonal z (three z) (PencilTwist.plus z.pair).1 (H z+K z) (by
    rw [roots,DualAxes.first,DualAxes.second] <;> rfl)
  cover := cover z
  squares := by
    intro u
    obtain ⟨v,m,d,g⟩ := PlaneSquares.all z (x := u) u.property
    exact ⟨⟨v,m⟩,fun w => Subtype.ext (g.1 w w.property)⟩

theorem simple : LieAlgebra.IsSimple k (alg z) := PlaneModel.simple (plane z)

theorem identify [IsAlgClosed k] : Nonempty (alg z ≃ₗ⁅k⁆ Sp8.Q k) :=
  PlaneRecognition.large (plane z) (dimensions z).1

end LieCharTwo.EvenPlane
