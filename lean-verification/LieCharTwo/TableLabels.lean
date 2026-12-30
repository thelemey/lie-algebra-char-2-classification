import LieCharTwo.PencilPlanes

namespace LieCharTwo.TableLabels

open Module LinearMap FanoDirections PencilLabels

variable {i j l i' j' l' : I}

def columns (i j l : I) : I →ₗ[ZMod 2] I where
  toFun x := x 0 • i + x 1 • j + x 2 • l
  map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
  map_smul' := by intros; simp [smul_add,smul_smul]

theorem columns_eq : columns i j l a = i ∧ columns i j l b = j ∧ columns i j l c = l := by
  simp [columns,a,b,c]

theorem invert (h : Free i j l) : Function.Bijective (columns i j l) := by
  have s : Function.Surjective (columns i j l) := by
    obtain ⟨x,y,z⟩ := columns_eq (i := i) (j := j) (l := l)
    intro u
    rcases PencilPlanes.cover i j l h u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨a,x⟩
    · exact ⟨b,y⟩
    · exact ⟨c,z⟩
    · exact ⟨a+b,by rw [map_add,x,y]⟩
    · exact ⟨a+c,by rw [map_add,x,z]⟩
    · exact ⟨b+c,by rw [map_add,y,z]⟩
    exact ⟨a+b+c,by rw [map_add,map_add,x,y,z]⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr s,s⟩

theorem match_labels (h : Free i j l) (d : Free i' j' l') :
    ∃ σ : I ≃ₗ[ZMod 2] I, σ i = i' ∧ σ j = j' ∧ σ l = l' := by
  let r := LinearEquiv.ofBijective _ (invert h)
  let t := LinearEquiv.ofBijective _ (invert d)
  obtain ⟨x,y,z⟩ : r a = i ∧ r b = j ∧ r c = l := columns_eq
  refine ⟨r.symm.trans t,?_⟩
  rw [← x,← y,← z,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    r.symm_apply_apply,r.symm_apply_apply,r.symm_apply_apply]
  exact columns_eq

variable {k T : Type*} [Field k] [AddCommGroup T] [Module k T] [FiniteDimensional k T]
  (χ : I → T →ₗ[k] k) (s : ∀ x, (∀ a, χ a x = 0) → x = 0)
  (add : ∀ x, ∀ a b, χ (a+b) x = χ a x + χ b x)
  (dim : finrank k T = 3) (f : Free i j l)

include s add dim f in
theorem chart : ∃ U : T ≃ₗ[k] k × k × k, ∀ x, U x = (χ i x,χ j x,χ l x) := by
  let r := (χ i).prod ((χ j).prod (χ l))
  have t : Function.Injective r := by
    apply ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have g : (χ i x,χ j x,χ l x) = (0,0,0) := mem_ker.mp hx
    simp only [Prod.mk.injEq] at g
    apply s
    intro a
    have z : χ 0 x = 0 := by simpa using add x 0 0
    rcases PencilPlanes.cover i j l f a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [add,g.1,g.2.1,g.2.2,z,add_zero]
  have e : finrank k T = finrank k (k × k × k) := by simp [Module.finrank_prod,dim]
  exact ⟨LinearEquiv.ofBijective r ⟨t,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp t⟩,fun _ => rfl⟩

end LieCharTwo.TableLabels
