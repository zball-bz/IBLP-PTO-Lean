import ZThree.JointInputs

/-! One additional block suffices to capture a witness with
arbitrarily many parameters. An already existential body at the
same level is handled by putting its witness and the requested
object into a single ordered pair.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {X : Type} {τ : Input D X} {P : X → Obj D → Prop}
    {i j r : ℕ} {b : Bool}

def Captures (W : Scope D) (τ : Input D X) (P : X → Obj D → Prop) (t : Obj D) :=
  ∀ x, WithinSet t τ x → (∃ y, W.has y ∧ P x y) → ∃ y, mem y t ∧ P x y

theorem Grade.weaken {Q : X → Prop} (p : Grade W b i τ Q) (l : i ≤ j) : Grade W b j τ Q := by
  induction l with
  | refl => exact p
  | step _ h => exact h.raise

theorem Packs.witness (k : Packs τ) (K : Space D) (s : Schemas W (r+1))
    (p : Grade W true r (extra τ) (fun w => P w.1 w.2)) :
    Require W K (r+1) (Captures W τ P) := by
  obtain ⟨c,f,a,d⟩ := k
  let R := fun z y => ∃ x, Active W τ x ∧ c x=z ∧ P x y
  have q : Grade W true r (TwoArgs D) (fun w => R w.1 w.2) := by
    let l := Subst.first W τ (TwoArgs D)
    let u := (Subst.second W τ (TwoArgs D)).pull (Mark.right W)
    exact d (s.rules r (by omega)) (Mark.left W) (p.comp (l.bind u))
  refine (Require.witness (R:=R) K s q).weaken ?_
  rintro t h e x u ⟨y,v,w⟩
  obtain ⟨z,m,x',_,eq,b⟩ := e _ (a _ h.pair _ u) ⟨y,v,x,u.active h.has,rfl,w⟩
  obtain rfl := f eq
  exact ⟨z,m,b⟩

theorem Packs.existential (k : Packs τ) (s : Prepared W (r+1) K)
    (p : Grade W false (r+1) (extra τ) (fun w => P w.1 w.2)) :
    Require W K (r+1) (Captures W τ P) := by
  obtain ⟨Q,d,e⟩ := Grade.sig.mp p
  have v := (s.schemas.rules r (by omega)).unpack d
  have t := k.witness (P:=Unpack Q) K s.schemas v
  refine (t.and s.toWorking (predecessor_requirement s)).weaken ?_
  rintro a h ⟨u,l⟩ x m ⟨y,j,n⟩
  have b := m.active h.has
  obtain ⟨z,c,g⟩ := (e (x,y) (b.extra j)).mp n
  have q : ∃ w, W.has w ∧ Unpack Q x w :=
    ⟨_,Scope.pair j c,_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,g⟩
  obtain ⟨w,o,y',d,z',f,_,q⟩ := u _ m q
  have v := Scope.down h.has o
  exact ⟨y',l w o _ d,(e _ (b.extra (Scope.lower v d))).mpr ⟨z',Scope.lower v f,q⟩⟩

#print axioms Packs.witness
#print axioms Packs.existential
end GapStudy.ThreeSort.Local.Obj
