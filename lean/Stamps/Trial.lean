import Stamps.Transport

/-! Grade accounting at the point of a challenge. Low gates use
only earlier markers. A challenge to a command at level s may bring
a command whose level is strictly below s. -/
namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive Supplies
variable {C : Scale} {T : Lineage} {m : ℕ} {D : Atlas C T m} {q : Presented}
  {u v w : C.G.W} {a : T.A} {s : ℕ}
  {j : T.Change a (D.key w)} {g : T.Change a (D.key v)}
  {P : D.stock.Fact w → Prop} {Q : D.stock.Fact v → Prop}

theorem Marks.atom (b : D.Marks w v g) (h : D.Operations) (e : (D.store q).Lift P Q)
    (p : Gate) (r : Plain j) (x : T.Env a) {t : T.Mask (D.key w)} {y : T.Mask (D.key v)}
    (z : T.Mask a) (l : Mask.Match (p.depth+1) (j.mask z) t)
    (d : Mask.Match (p.depth+1) y (g.mask z)) :
    Rights.atom P p t (j.env x) → Rights.atom Q p y (g.env x) := by
  cases p with
  | eq | rel => exact id
  | mem => exact e (b.member h q r _ _)
  | elem => exact e (b.element h q r _ _)
  | _ => exact e (b.gate q _ r _ z l d)

theorem Marks.inputs (b : D.Marks w v g) (h : D.Operations) (e : (D.store q).Lift P Q)
    (p : Gate) (r : Plain j) (x : T.Env a) {t : T.Mask (D.key w)} {y : T.Mask (D.key v)}
    (back : ∀ o, T.Old o (D.key w) → T.Old o a)
    (z : T.Mask a) (l : Mask.Match p.depth (j.mask z) t)
    (d : Mask.Match p.depth y (g.mask z)) :
    Rights.inputs P p t (j.env x) → Rights.inputs Q p y (g.env x) := by
  cases p with
  | nand p t =>
    intro k
    exact ⟨b.atom h e p r x z (l.restrict (by rw [Gate.depth];omega))
      (d.restrict (by rw [Gate.depth];omega)) k.1,
      b.atom h e t r x z (l.restrict (by rw [Gate.depth];omega))
      (d.restrict (by rw [Gate.depth];omega)) k.2⟩
  | bar k p =>
    cases k
    · rintro ⟨n,v⟩
      exact ⟨n,b.atom h e p r (x.number n) z l d v⟩
    rintro ⟨X,v⟩
    let Y : T.Real a := ⟨X.val,by
      obtain ⟨_|⟨o,k,p,n,l,s⟩,u⟩ := X
      · trivial
      exact ⟨back _ u.1,u.2⟩⟩
    have Y' : j.name Y=X := Subtype.ext (r.label _)
    refine ⟨g.name Y,?_⟩
    have z' := b.atom h e p r (x.real Y) z l d
    rw [Change.real,Change.real,Y'] at z'
    exact z' v
  | _ => exact id

theorem Access.trial {g : T.Change (D.key w) (D.key v)} (b : D.Access s w v g)
    (h : D.Operations) (e : (D.store q).Lift P Q) (k : ℕ) (p : Body) (l : p.depth ≤ s)
    (a : T.Env (D.key w)) :
    D.rights.trial P k p a → D.rights.trial Q k p (g.env a) := by
  rintro ⟨z,t⟩
  refine ⟨g.name ∘ z,?_⟩
  rw [← Change.over]
  cases p with
  | base p =>
    obtain ⟨m,u,v⟩ := t
    refine ⟨g.mask m,Mask.OK.move u g,?_⟩
    have d := b.marks.atom h e (Gate.matrix p) (j:=Change.ident _) rfl (a.over k z) m
      (t:=m) (by rw [Change.mask_id]; exact .refl _ _) (.refl _ _)
    rw [Change.env_id] at d
    exact d v
  | pi j r => exact e (b.command q j r (.inl l) _) t

#print axioms Access.trial
end GapStudy.Refutation.Atlas
