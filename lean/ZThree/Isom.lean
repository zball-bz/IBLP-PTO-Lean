import ZThree.Menu

/-!
The partial map between presentations is represented by a binary
relation on the old real labels. Each property used in the induction
on the height is itself low.
-/
namespace GapStudy.ThreeSort.Local.View
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {S T V : View M}
  {R Q : M.R → M.R → Prop} {a b c d x y z : M.R}
  {X : Type} {Γ : Ctx M X} {P U : X → M.R → Prop} {K L : X → M.R → M.R → Prop}
  {A D : X → View M}

structure Onto (P U : M.R → Prop) (R : M.R → M.R → Prop) : Prop where
  left : ∀ x y, R x y → P x
  right : ∀ x y, R x y → U y
  forth : ∀ x, P x → ∃ y, R x y
  back : ∀ y, U y → ∃ x, R x y
  equiv : ∀ x y z w, R x y → R z w → (x=z ↔ y=w)

structure Iso (S T : View M) (R : M.R → M.R → Prop) : Prop extends Onto S.has T.has R where
  edge : ∀ x y z w, R x y → R z w → (S.mem x z ↔ T.mem y w)
  order : ∀ x y z w, R x y → R z w → (S.lt x z ↔ T.lt y w)

theorem Onto.single {P U : M.R → Prop} (h : Onto P U R) (a : R x y) (b : R x z) : y=z :=
  (h.equiv _ _ _ _ a b).mp rfl

theorem Onto.inject {P U : M.R → Prop} (h : Onto P U R) (a : R x z) (b : R y z) : x=y :=
  (h.equiv _ _ _ _ a b).mpr rfl

theorem Onto.reverse {P U : M.R → Prop} (h : Onto P U R) : Onto U P (flip R) where
  left _ _ p := h.right _ _ p
  right _ _ p := h.left _ _ p
  forth := h.back
  back := h.forth
  equiv _ _ _ _ p q := (h.equiv _ _ _ _ p q).symm

theorem Iso.reverse (h : Iso S T R) : Iso T S (flip R) where
  toOnto := h.toOnto.reverse
  edge _ _ _ _ p q := (h.edge _ _ _ _ p q).symm
  order _ _ _ _ p q := (h.order _ _ _ _ p q).symm

theorem Iso.refl (S : View M) : Iso S S (fun x y => S.has x ∧ x=y) where
  left _ _ p := p.1
  right _ _ p := p.2 ▸ p.1
  forth _ h := ⟨_,h,rfl⟩
  back _ h := ⟨_,h,rfl⟩
  equiv := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl
  edge := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl
  order := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl

theorem Iso.join (h : Iso S T R) (k : Iso T V Q) :
    Iso S V (fun a b => ∃ y, R a y ∧ Q y b) where
  left _ _ p := by obtain ⟨_,e,_⟩ := p; exact h.left _ _ e
  right _ _ p := by obtain ⟨_,_,e⟩ := p; exact k.right _ _ e
  forth x l := by
    obtain ⟨y,a⟩ := h.forth _ l
    obtain ⟨z,b⟩ := k.forth _ (h.right _ _ a)
    exact ⟨z,y,a,b⟩
  back x l := by
    obtain ⟨y,a⟩ := k.back _ l
    obtain ⟨z,b⟩ := h.back _ (k.left _ _ a)
    exact ⟨z,y,b,a⟩
  equiv := by
    rintro _ _ _ _ ⟨_,e,f⟩ ⟨_,m,n⟩
    exact (h.equiv _ _ _ _ e m).trans (k.equiv _ _ _ _ f n)
  edge := by
    rintro _ _ _ _ ⟨_,e,f⟩ ⟨_,m,n⟩
    exact (h.edge _ _ _ _ e m).trans (k.edge _ _ _ _ f n)
  order := by
    rintro _ _ _ _ ⟨_,e,f⟩ ⟨_,m,n⟩
    exact (h.order _ _ _ _ e m).trans (k.order _ _ _ _ f n)

theorem quad {f : X → M.R → M.R → M.R → M.R → Prop}
    (r : Two Γ K) (h : ∀ {Y : Type} {Δ : Ctx M Y} {π : Y → X}, Map Δ Γ π →
      ∀ {x y z w}, Term Δ.real x → Term Δ.real y → Term Δ.real z → Term Δ.real w →
        Simple Δ (fun u => f (π u) (x u) (y u) (z u) (w u))) :
    Simple Γ (fun a => ∀ x y z w, K a x y → K a z w → f a x y z w) := by
  refine allR ?_
  intro Y Δ π m x p
  refine allR ?_
  intro Z Θ ρ n y q
  refine allR ?_
  intro T Λ σ s z v
  refine allR ?_
  intro U Ξ τ l w t
  let j := s.trans l
  let e := n.trans j
  let g := m.trans e
  exact (r.test g (e.real p) (j.real q)).imp ((r.test g (l.real v) t).imp
    (h g (e.real p) (j.real q) (l.real v) t))

theorem onto_def (p : One Γ P) (u : One Γ U) (r : Two Γ K) :
    Simple Γ (fun z => Onto (P z) (U z) (K z)) := by
  have a : Simple Γ (fun z => ∀ x y, K z x y → (P z x ∧ U z y)) := by
    refine allR ?_
    intro Y Δ π m x l
    refine allR ?_
    intro Z Θ ρ n y t
    let f := m.trans n
    exact (r.test f (n.real l) t).imp ((p.test f (n.real l)).and (u.test f t))
  have b : Simple Γ (fun z => ∀ x, P z x → ∃ y, K z x y) := by
    refine allR ?_
    intro Y Δ π m x l
    refine (p.test m l).imp (exR ?_)
    intro Z Θ ρ n y t
    exact r.test (m.trans n) (n.real l) t
  have c : Simple Γ (fun z => ∀ y, U z y → ∃ x, K z x y) := by
    refine allR ?_
    intro Y Δ π m y l
    refine (u.test m l).imp (exR ?_)
    intro Z Θ ρ n x t
    exact r.test (m.trans n) t (n.real l)
  have d := quad (f:=fun _ x y z w => x=z ↔ y=w) r (fun _ _ _ _ _ l k t v =>
    (Simple.eqR l t).iff (Simple.eqR k v))
  refine (a.and (b.and (c.and d))).congr ?_
  exact fun _ => ⟨fun ⟨t,b,c,d⟩ =>
    ⟨fun x y h => (t x y h).1,fun x y h => (t x y h).2,b,c,d⟩,
    fun h => ⟨fun x y a => ⟨h.left x y a,h.right x y a⟩,h.forth,h.back,h.equiv⟩⟩

theorem iso_def (a : Visible Γ A) (d : Visible Γ D) (r : Two Γ K) :
    Simple Γ (fun z => Iso (A z) (D z) (K z)) := by
  have l := quad (f:=fun a x y z w => (A a).mem x z ↔ (D a).mem y w) r
    (fun m _ _ _ _ x y z w => (a.mem.test m x z).iff (d.mem.test m y w))
  have g := quad (f:=fun a x y z w => (A a).lt x z ↔ (D a).lt y w) r
    (fun m _ _ _ _ x y z w => (a.lt.test m x z).iff (d.lt.test m y w))
  exact ((onto_def a.has d.has r).and (l.and g)).congr fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.toOnto,h.edge,h.order⟩⟩

#print axioms iso_def
end GapStudy.ThreeSort.Local.View
