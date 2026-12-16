import ZThree.AgreementForce

/-! A single simultaneous decision supplies actual hull witnesses
for every true existential instance. The condition finally used
may be outside the hull; the earlier deciding condition, used for
the choice of a witness, is inside.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {P a t p μ : Obj D}
    {F : X × Obj D → Obj D → Prop} {E : Obj D → X × Obj D → Obj D → Prop}

def ExistsOver (a : Obj D) (F : X × Obj D → Obj D → Prop) (x : X) (p : Obj D) :=
  ∃ y, mem y a ∧ F (x,y) p

def Witnessed (P a : Obj D) (τ : Input D X) (F : X × Obj D → Obj D → Prop) (t p : Obj D) :=
  ∀ x, WithinSet t τ x → ∀ r, Stronger P p r →
    Positive P (ExistsOver a F x) r → ∃ y, mem y t ∧ F (x,y) r

theorem exists_over (s : Setting W a μ)
    (h : Plain W (extra (extra τ)) (fun w => F w.1 w.2)) :
    Plain W (extra τ) (fun w => ExistsOver a F w.1 w.2) := by
  refine Plain.existsPart false (Mark.const s.dom) ?_
  intro Y υ π m y t
  let k := (Subst.fst W τ).trans m
  exact h.comp ((k.bind t).bind (m.pull (Mark.snd W τ)))

omit [Adequate D] in
theorem exists_persistent (h : ∀ x, WithinSet a (extra τ) x → Regular P (F x))
    (x : X) (m : WithinSet a τ x) : Persistent P (ExistsOver a F x) :=
  Decision.and_dense (H:=fun y => F (x,y)) P fun _ l => (h _ (m.bind l)).keep

theorem witness_hit (s : Setting W a μ) (u : W.has P) (v : Sub P a) (k : Track W a τ)
    (l : Plain W (extra (extra τ)) (fun w => F w.1 w.2))
    (h : ∀ x, WithinSet a (extra τ) x → Regular P (F x)) :
    Achievable W a μ P (Witnessed P a τ F) := by
  let Q := fun w : X × Obj D => fun y => F (w.1,y) w.2
  have d : Plain W (extra (extra τ)) (fun w => Q w.1 w.2) := by
    let j := (Subst.fst W τ).trans (Subst.fst W (extra τ))
    exact l.comp ((j.bind (Mark.snd W (extra τ))).bind (Mark.snd W τ).fst)
  have a' := decide s u v k (exists_over s l) (exists_persistent h)
  have b := ((k.up s).reflect (P:=Q) s d).toGoal P
  refine (a'.and s b).weaken ?_
  rintro t _ e p _ ⟨m,n⟩ x q r g z
  obtain ⟨w,c,f,o,t'⟩ := m x q
  have l : Stronger P w r := ⟨g.1,o.trans g.2⟩
  have j : ExistsOver a F x w := by
    apply t'.resolve_right
    intro y
    obtain ⟨b,k,u⟩ := z.hit g.1
    exact y ⟨_,k.1,l.2.trans k.2,u⟩
  obtain ⟨y,m,g⟩ := n _ (q.bind c) j
  exact ⟨y,m,(h (x,y) ((q.bind m).up e)).keep _ f g _ l⟩

omit [Adequate D] in
theorem exists_settles (v : Sub t a) (h : Witnessed P a τ F t p)
    (q : ∀ x, WithinSet t (extra τ) x → Settles P (F x) (E t x) p)
    (x : X) (d : WithinSet t τ x) :
    Settles P (Positive P (ExistsOver a F x)) (ExistsOver t (E t) x) p := by
  intro i l r m
  constructor
  · intro b
    obtain ⟨y,k,s⟩ := h _ d _ (l.trans m) b
    exact ⟨_,k,(q (x,y) (d.bind k) _ l _ m).mp s⟩
  rintro ⟨y,k,s⟩ z n j
  exact ⟨z,n,.refl _,y,v _ k,(q (x,y) (d.bind k) _ l _ (m.trans ⟨n,j⟩)).mpr s⟩

#print axioms witness_hit
#print axioms exists_settles
end GapStudy.ThreeSort.Local.Obj
