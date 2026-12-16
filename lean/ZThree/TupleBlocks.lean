import ZThree.Collection

/-! Pairing two witnesses inside the same existential block.
Projection to the components is bounded by the canonical order of
the supplied pair, so the preceding level of rules suffices.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {P Q : X → Prop} {R : X → Obj D → Prop}
    {j : ℕ} {b : Bool}

def Unpack (P : (X × Obj D) × Obj D → Prop) (x : X) (w : Obj D) :=
  ∃ y, before y w ∧ ∃ z, before z w ∧ w=pair y z ∧ P ((x,y),z)

theorem Rules.unpack (s : Rules W j) {P : (X × Obj D) × Obj D → Prop}
    (p : Grade W b j (extra (extra τ)) P) :
    Grade W b j (extra τ) (fun w => Unpack P w.1 w.2) := by
  refine s.existsPart true (Mark.snd W τ) ?_
  intro Y υ π m y h
  refine s.existsPart true (m.pull (Mark.snd W τ)) ?_
  intro Z κ ρ n z k
  let t := m.trans n
  let e := ((Subst.fst W τ).trans t).bind (n.pull h)
  exact s.both ((Plain.pair (t.pull (Mark.snd W τ)) (n.pull h) k).grade _ _)
    (p.comp (e.bind k))

theorem Rules.flatten (s : Rules W j) {P : (X × Obj D) × Obj D → Prop}
    (p : Grade W true j (extra (extra τ)) P) :
    Grade W false (j+1) τ (fun x => ∃ y, W.has y ∧ ∃ z, W.has z ∧ P ((x,y),z)) := by
  refine Grade.sig.mpr ⟨_,s.unpack p,fun x _ => ?_⟩
  constructor
  · rintro ⟨y,m,z,n,t⟩
    exact ⟨_,Scope.pair m n,_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,t⟩
  rintro ⟨w,m,y,p,z,q,_,t⟩
  exact ⟨_,Scope.lower m p,_,Scope.lower m q,t⟩

theorem Rules.unbound (s : Rules W j)
    (p : Grade W false (j+1) (extra τ) (fun w => R w.1 w.2)) :
    Grade W false (j+1) τ (fun x => ∃ y, W.has y ∧ R x y) := by
  obtain ⟨A,u,e⟩ := Grade.sig.mp p
  exact (s.flatten u).congr fun x h => exists_congr fun y =>
    and_congr_right fun k => (e (x,y) (h.extra k)).symm

theorem Rules.all_unbound (s : Rules W j)
    (p : Grade W true (j+1) (extra τ) (fun w => R w.1 w.2)) :
    Grade W true (j+1) τ (fun x => ∀ y, W.has y → R x y) :=
  Grade.flip ((s.unbound (R:=fun x y => ¬R x y) p.neg).congr fun _ _ => by simp)

theorem Rules.meet (s : Rules W j) (p : Grade W false (j+1) τ P)
    (q : Grade W false (j+1) τ Q) :
    Grade W false (j+1) τ (fun x => P x ∧ Q x) := by
  obtain ⟨A,u,e⟩ := Grade.sig.mp p
  obtain ⟨B,v,f⟩ := Grade.sig.mp q
  have a := u.comp (.fst W (extra τ))
  let l := (Subst.fst W τ).trans (.fst W (extra τ))
  have c := v.comp (l.bind (Mark.snd W (extra τ)))
  refine (s.flatten (s.both a c)).congr ?_
  intro x h
  rw [e _ h,f _ h]
  exact ⟨fun ⟨y,i,z,k,g,t⟩ => ⟨⟨_,i,g⟩,⟨_,k,t⟩⟩,
    fun ⟨⟨y,i,g⟩,⟨z,k,t⟩⟩ => ⟨y,i,z,k,g,t⟩⟩

theorem Rules.join (s : Rules W j) (p : Grade W false (j+1) τ P)
    (q : Grade W false (j+1) τ Q) :
    Grade W false (j+1) τ (fun x => P x ∨ Q x) := by
  obtain ⟨A,u,e⟩ := Grade.sig.mp p
  obtain ⟨B,v,f⟩ := Grade.sig.mp q
  refine Grade.sig.mpr ⟨_,s.either u v,fun x h => ?_⟩
  rw [e _ h,f _ h]
  exact ⟨fun w => w.elim (fun ⟨y,k,l⟩ => ⟨y,k,.inl l⟩)
    (fun ⟨y,k,l⟩ => ⟨y,k,.inr l⟩),
    fun ⟨y,k,l⟩ => l.imp (fun u => ⟨_,k,u⟩) (fun u => ⟨_,k,u⟩)⟩

theorem Rules.step_both (s : Rules W j) (p : Grade W b (j+1) τ P)
    (q : Grade W b (j+1) τ Q) :
    Grade W b (j+1) τ (fun x => P x ∧ Q x) := by
  cases b with
  | false => exact s.meet p q
  | true => exact Grade.flip ((s.join p.neg q.neg).congr fun _ _ => by tauto)

#print axioms Rules.unbound
#print axioms Rules.step_both
end GapStudy.ThreeSort.Local.Obj
