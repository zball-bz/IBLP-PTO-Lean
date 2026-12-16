import ZThree.Extensions

/-!
Closure under outputs and under retrieval of the earliest pair
of parameters for a fixed instruction. Lexicographic minimality
reduces to two one-place least-witness operations.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {A μ t : Obj D} {p : Clause}

def OutputClosed (A t : Obj D) (p : Clause) :=
  ∀ i x y z, mem i t → mem x t → mem y t → mem z A → Extension i p x y z → mem z t

def LeftParam (p : Clause) (i z x : Obj D) :=
  before x i ∧ ∃ y, before y i ∧ Extension i p x y z

def RightParam (p : Clause) (i z x y : Obj D) := before y i ∧ Extension i p x y z

def ParamsClosed (A t : Obj D) (p : Clause) :=
  ∀ i z x y, mem i t → mem z t → mem x A → mem y A →
    First (LeftParam p i z) x → First (RightParam p i z x) y → mem x t ∧ mem y t

omit [Adequate D] in
theorem in_two {i x : Obj D} (a : mem i t) (b : mem x t) :
    WithinSet t (TwoArgs D) (i,x) := by
  rintro _ (rfl|rfl)
  · exact a
  exact b

theorem output_closed (s : Setting W A μ) (p : Clause) :
    Demand W A μ (fun t => OutputClosed A t p) := by
  let R := fun w : (Obj D × Obj D) × Obj D => fun z => Extension w.1.1 p w.1.2 w.2 z
  let τ := extra (TwoArgs D)
  have h : Plain W (extra τ) (fun w => R w.1 w.2) :=
    extension_plain p (Mark.left W).fst.fst (Mark.right W).fst.fst
      (Mark.snd W (TwoArgs D)).fst (Mark.snd _ _)
  refine (((Track.two s).up s).reflect (P:=R) s h).weaken ?_
  intro t _ _ q i x y z a b c v e
  obtain ⟨u,m,l⟩ := q _ ((in_two a b).bind c) ⟨z,v,e⟩
  exact (Extension.unique l e) ▸ m

theorem params_closed (s : Setting W A μ) (p : Clause) :
    Demand W A μ (fun t => ParamsClosed A t p) := by
  let F := fun w : Obj D × Obj D => LeftParam p w.1 w.2
  let G := fun w : (Obj D × Obj D) × Obj D => RightParam p w.1.1 w.1.2 w.2
  let τ := TwoArgs D
  have h : Plain W (extra τ) (fun w => F w.1 w.2) := by
    have a := Mark.snd W τ
    have b := (Mark.left W).fst
    refine (Plain.before a b).and (Plain.some (R:=fun (w : (Obj D × Obj D) × Obj D) y =>
      Extension w.1.1 p w.2 y w.1.2) true b ?_)
    exact extension_plain p b.fst a.fst (Mark.snd _ _) (Mark.right W).fst.fst
  have l : Plain W (extra (extra τ)) (fun w => G w.1 w.2) :=
    (Plain.before (Mark.snd W _) (Mark.left W).fst.fst).and
      (extension_plain p (Mark.left W).fst.fst (Mark.snd W τ).fst (Mark.snd _ _)
        (Mark.right W).fst.fst)
  have k := (Track.two s).minimum (P:=F) s h
  have m := ((Track.two s).up s).minimum (P:=G) s l
  refine (k.and s m).weaken ?_
  rintro t _ _ ⟨u,v⟩ i z x y a b c d e f
  have x' := u _ (in_two a b) x c e
  exact ⟨x',v _ ((in_two a b).bind x') y d f⟩

def Knows (a t : Obj D) :=
  (∀ p ∈ D.ops, ElementaryClause a t p) ∧
  (∀ p ∈ D.ops, OutputClosed a t p) ∧
  ∀ p ∈ D.ops, ParamsClosed a t p

theorem knows (s : Setting W A μ) : Demand W A μ (Knows A) :=
  (menu_demand s).and s
    ((Demand.all_list s (fun p t => OutputClosed A t p) D.ops (fun p _ => output_closed s p)).and s
      (Demand.all_list s (fun p t => ParamsClosed A t p) D.ops (fun p _ => params_closed s p)))

#print axioms knows
end GapStudy.ThreeSort.Local.Obj
