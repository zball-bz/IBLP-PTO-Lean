import Refutation.Site

/-! Dense semantics of the source calculus. With tagged arithmetic the
ambient set variables may all range over the unique empty predicate.
Actual reals and families are first-order objects. -/
namespace GapStudy.Refutation.Language
open OneY.PairPTO.ACA.Second Formula Function
variable {S : Site} {A : Fibre S} (L : Language A) {w v : S.W}

/-- There is no assumption of a particular generic filter. -/
def force {u : S.W} (ρ : ℕ → A.D u) : Formula → Prop
  | .eq i j => L.same (ρ i) (ρ j)
  | .rel r i j => L.rel r (ρ i) (ρ j)
  | .mem _ _ => False
  | .neg p => ∀ ⦃z⦄ (f : S.Hom u z), ¬ force (A.push f ρ) p
  | .and p q => force ρ p ∧ force ρ q
  | .ex i p => ∀ ⦃z⦄ (f : S.Hom u z), ∃ t, ∃ g : S.Hom z t, ∃ a : A.D t,
      force (update (A.push (S.comp f g) ρ) i a) p
  | .exSet _ p => force ρ p

variable {ρ σ : ℕ → A.D w} {p q : Formula}

theorem keep (f : S.Hom w v) (e : L.force ρ p) : L.force (A.push f ρ) p := by
  induction p generalizing w v with
  | eq => exact L.incE f e
  | rel => exact L.incR f e
  | mem => exact False.elim e
  | neg p _ =>
    rw [force] at *
    intro u g
    simpa only [Fibre.push_comp] using e (S.comp f g)
  | and _ _ ip iq => exact ⟨ip f e.1,iq f e.2⟩
  | ex i p _ =>
    rw [force] at *
    intro u g
    obtain ⟨z,h,x,a⟩ := e (S.comp f g)
    exact ⟨z,h,x,by simpa only [Fibre.push_comp] using a⟩
  | exSet _ _ ih => exact ih f e

theorem refute (e : L.force ρ (.neg p)) : ¬ L.force ρ p := by
  simpa only [Fibre.push_unit] using e (S.unit w)

theorem reg (e : ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
    L.force (A.push (S.comp f g) ρ) p) : L.force ρ p := by
  induction p generalizing w with
  | eq => exact L.regE _ _ e
  | rel => exact L.regR _ _ _ e
  | mem =>
    obtain ⟨_,_,h⟩ := e (S.unit w)
    exact h
  | neg p _ =>
    rw [force]
    intro v f h
    obtain ⟨u,g,a⟩ := e f
    rw [Fibre.push_comp] at a
    exact L.refute a (L.keep g h)
  | and _ _ ip iq =>
    rw [force]
    constructor
    · apply ip
      intro v f
      obtain ⟨u,g,a⟩ := e f
      exact ⟨u,g,a.1⟩
    apply iq
    intro v f
    obtain ⟨u,g,a⟩ := e f
    exact ⟨u,g,a.2⟩
  | ex i p _ =>
    rw [force]
    intro v f
    obtain ⟨u,g,a⟩ := e f
    obtain ⟨z,k,x,b⟩ := a (S.unit u)
    exact ⟨z,S.comp g k,x,by simpa only [Fibre.push_comp,Fibre.push_unit] using b⟩
  | exSet _ _ ih => exact ih e

theorem by_contra (a : ∀ ⦃v⦄ (f : S.Hom w v), L.force (A.push f ρ) (.neg p) → False) :
    L.force ρ p := by
  apply L.reg
  intro v f
  by_contra h
  exact a f fun {u} g k => h ⟨u,g,by rwa [Fibre.push_comp]⟩

theorem add {i : ℕ} {x : A.D w} (h : L.force (update ρ i x) p) : L.force ρ (.ex i p) := by
  intro v f
  exact ⟨v,S.unit v,A.map f x,by simpa only [Fibre.push_comp,Fibre.push_unit,
    Fibre.push_update] using L.keep f h⟩

@[simp] theorem imp (ρ : ℕ → A.D w) (p q : Formula) :
    L.force ρ (.imp p q) ↔ ∀ ⦃v⦄ (f : S.Hom w v),
      L.force (A.push f ρ) p → L.force (A.push f ρ) q := by
  constructor
  · intro a v f h
    apply L.by_contra
    intro u g n
    exact a (S.comp f g) (by rw [Fibre.push_comp,force]; exact ⟨L.keep g h,n⟩)
  exact fun a _ f h => L.refute h.2 (a f h.1)

theorem mp (h : L.force ρ (.imp p q)) (a : L.force ρ p) : L.force ρ q := by
  have r := (L.imp _ _ _).mp h (S.unit w)
  rw [Fibre.push_unit] at r; exact r a

@[simp] theorem all (ρ : ℕ → A.D w) (i : ℕ) (p : Formula) :
    L.force ρ (.all i p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : A.D v),
      L.force (update (A.push f ρ) i x) p := by
  constructor
  · intro a v f x
    apply L.by_contra
    intro u g n
    apply a (S.comp f g)
    rw [Fibre.push_comp]
    rw [Fibre.push_update] at n
    exact L.add n
  intro b v f n
  obtain ⟨u,g,x,k⟩ := n (S.unit v)
  rw [Fibre.push_comp,Fibre.push_unit] at k
  exact L.refute k (by simpa only [Fibre.push_comp] using b (S.comp f g) x)

theorem inst (i : ℕ) (x : A.D w) (h : L.force ρ (.all i p)) :
    L.force (update ρ i x) p := by
  simpa only [Fibre.push_unit] using (L.all _ _ _).mp h (S.unit w) x

@[simp] theorem allSet (ρ : ℕ → A.D w) (i : ℕ) (p : Formula) :
    L.force ρ (.allSet i p) ↔ L.force ρ p :=
  ⟨fun h => L.by_contra fun {_} f k => h f k, fun h _ f k => L.refute k (L.keep f h)⟩

end GapStudy.Refutation.Language
