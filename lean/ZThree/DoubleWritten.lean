import ZThree.DoubleReflect

/-! Once the family quantifiers are restricted to a given set, the
graph of the comprehension operation is bounded. Thus a higher
region can contain the output at any fixed formula complexity. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
namespace Frame
variable (A : Frame W) {s : X → Fields D}

def written (t : Obj D) (s : Fields D) (k : Kind) (p : Front) (v : Obj D) :=
  Sub v (A.domainOf k) ∧ ∀ y, mem y (A.domainOf k) →
    (mem y v ↔ A.localRead t (s.bind k y) p)

theorem written_plain {z v : X → Obj D} (u : Mark W τ z) (m : Mark W τ v)
    (k : Kind) (p : Front) (h : Fields.Given W τ s) :
    Plain W τ (fun x => A.written (z x) (s x) k p (v x)) := by
  have l := Mark.const (τ:=τ) (A.domain_has k)
  refine (sub_plain m l).and ?_
  refine Plain.each (R:=fun x y => mem y (v x) ↔ A.localRead (z x) ((s x).bind k y) p)
    false l ?_
  exact (Plain.mem (Mark.snd W τ) m.fst).iff (A.local_plain u.fst p
    ((h.pull (Subst.fst W τ)).bind k (Mark.snd W τ)))

theorem written_exists (u : W.has t) (k : Kind) (p : Front)
    (h : Fields.Given W τ s) {x : X} (e : Active W τ x) :
    ∃ y, W.has y ∧ A.written t (s x) k p y := by
  have g : Fields.Given W (OneArg D) (fun _ => s x) :=
    fun i => ⟨Mark.const ((h i).1.active e),Mark.const ((h i).2.1.active e),
      Mark.const ((h i).2.2.active e)⟩
  obtain ⟨y,v,l⟩ := (A.local_plain (Mark.const u) p (g.bind k (Mark.id W))).fast.sep
    (A.domain_has k)
  exact ⟨y,v,fun _ m => ((l _).mp m).1,
    fun _ m => (l _).trans (and_iff_right m)⟩

def Contains (τ : Input D X) (s : X → Fields D) (k : Kind) (p : Front) (b : Obj D) :=
  ∀ x, WithinSet b τ x → ∀ t, mem t b → ∃ y, mem y b ∧ A.written t (s x) k p y

theorem contains (w : Prepared W (r+1) K) (p : Front) (k : Kind)
    (j : Packs τ) (h : Fields.Given W τ s) :
    Require W K (r+1) (A.Contains τ s k p) := by
  let R := fun z : X × Obj D => A.written z.2 (s z.1) k p
  have u : Plain W (extra (extra τ)) (fun z => R z.1 z.2) :=
    A.written_plain (Mark.snd W τ).fst (Mark.snd W _) k p
      (h.pull ((Subst.fst W τ).trans (Subst.fst W (extra τ))))
  refine (j.up.existential (P:=R) w (u.grade _ _)).weaken ?_
  intro b v e x a t l
  exact e _ (a.bind l) (A.written_exists (Scope.down v.has l) k p h (a.active v.has))

end Frame
#print axioms Frame.contains
end GapStudy.ThreeSort.Double
