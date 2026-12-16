import ZThree.Markers

/-!
A common bound for uniformly recognizable ordinal values indexed by
any fixed stage. The relation is allowed to be partial. Only uniqueness
on ordinal outputs is required, and no uniform selection of names.
-/
namespace GapStudy.ThreeSort.Local.Obj
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space
variable {M : Model} {D : Basis M} [Adequate D]
    {X Y : Type} {Γ : Ctx M X} {S : X → Space D} {x : X → Obj D}
    {H : X → Height D.B} {r : ℕ} {R : Obj D → Obj D → Prop}
noncomputable section

def certificate (A : Space D) (R : Obj D → Obj D → Prop) (x : M.R) (p e : M.F) :=
  ∃ a : A.model.has x, ∃ v : Eligible D.B p e, R (place A ⟨x,a⟩) (represented D ⟨p,e,v⟩)

theorem Binary.certify (d : Binary false (r+1) R) (A : Space D)
    (u : ∀ x, Inside A x → ∀ y z, Ordinal y → Ordinal z → R x y → R x z → y=z) :
    Height.Names D.B r (certificate A R) := by
  obtain ⟨W,k⟩ := d
  obtain ⟨V,l,m⟩ := Space.common A W
  constructor
  · intro X Γ x p e h a b
    refine dguard ((A.small.has h).toDef _ _) ?_
    intro Y Δ π n g
    refine dguard ((eligible_def D.B (n.fam a) (n.fam b)).toDef _ _) ?_
    intro Z Θ ρ f w
    let c := fun z => place A ⟨x (π (ρ z)),g (ρ z)⟩
    let H := fun z => (⟨_,_,w z⟩ : Height D.B)
    have i : Address Θ (fun _ => A) c :=
      ⟨fun z => ⟨_,g (ρ z)⟩,real ((n.trans f).real h),fun _ => rfl⟩
    have t : Height.Visible Θ H := ⟨(n.trans f).fam a,(n.trans f).fam b⟩
    let P := fun z y => y=represented D (H z) ∧ R (c z) y
    have q : Exist (r+1) Θ (fun z => ∃ y, P z y) := by
      refine exClass (.const V) ?_
      intro U Ξ σ j T s o y v
      have ca := (i.comp j).up ((Forward.fixed l).trans o)
      exact ((v.names s (t.comp j)).weaken (Nat.succ_le_succ (Nat.zero_le _))).and
        (k s ((Forward.fixed m).trans o) (seen_two ca v))
    exact q.congr fun z => by simp [P,c,H]
  · exact fun ⟨_,v,_⟩ => v
  · exact fun ⟨a,_,_⟩ => A.good.support _ a
  rintro x H K ⟨a,_,t⟩ ⟨_,_,v⟩
  exact represented_eq.mp (u _ ⟨⟨x,a⟩,rfl⟩ _ _ (represented_ord _ H) (represented_ord _ K) t v)

theorem certificate_iff (A : Space D) (R : Obj D → Obj D → Prop) (H : Height D.B) :
    Height.Names.Presents (certificate A R) H ↔ ∃ x, Inside A x ∧ R x (represented D H) := by
  constructor
  · rintro ⟨i,K,⟨a,_,v⟩,e⟩
    exact ⟨_,⟨⟨i,a⟩,rfl⟩,(represented_eq.mpr e : represented D K=represented D H) ▸
      (show R (place A ⟨i,a⟩) (represented D K) from v)⟩
  rintro ⟨_,⟨i,rfl⟩,v⟩
  exact ⟨_,H,⟨i.property,H.checked,v⟩,Height.Eqv.refl _⟩

theorem Binary.restrict_bound (d : Binary false (r+1) R) (t : LevelCA M (r+1))
    (A : Space D)
    (u : ∀ x, Inside A x → ∀ y z, Ordinal y → Ordinal z → R x y → R x z → y=z) :
    ∃ V : Space D, ∀ y, Ordinal y →
      (∀ z, mem z y → ∃ x, Inside A x ∧ R x z) → mem y (ordinal V) := by
  obtain ⟨H,k⟩ := (d.certify A u).point_bound t
  refine ⟨(ofHeight D H).next,?_⟩
  intro y o h
  obtain ⟨S,rfl⟩ := all_ordinals o
  refine ordinal_lt.mpr (Space.lt_next.mpr (k S.h ?_))
  intro i a
  exact (certificate_iff A R _).mpr (h _ (ordinal_lt.mpr (at_lt a)))

theorem Binary.bound (d : Binary false (r+1) R) (t : LevelCA M (r+1))
    (A : Space D)
    (u : ∀ x, Inside A x → ∀ y z, Ordinal y → Ordinal z → R x y → R x z → y=z)
    (down : ∀ x, Inside A x → ∀ y, Ordinal y → R x y →
      ∀ z, mem z y → ∃ v, Inside A v ∧ R v z) :
    ∃ V : Space D, ∀ x, Inside A x → ∀ y, Ordinal y → R x y → Inside V y := by
  obtain ⟨V,h⟩ := d.restrict_bound t A u
  exact ⟨V,fun _ a _ o e => ((mem_ordinal _ _).mp (h _ o (down _ a _ o e))).1⟩

end
#print axioms Binary.certify
#print axioms Binary.restrict_bound
#print axioms Binary.bound
end GapStudy.ThreeSort.Local.Obj
