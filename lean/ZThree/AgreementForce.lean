import ZThree.Boolean

/-! Simultaneous stability after a single meeting condition.
The second strengthening is retained in the statement. This is
what permits a further prescribed interval of bits after meeting
the countable family. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} {W : Scope D}
    {P a t p q r μ : Obj D} {F G H E : Obj D → Prop}

def Settles (P : Obj D) (F E : Obj D → Prop) (p : Obj D) :=
  ∀ q, Stronger P p q → ∀ r, Stronger P q r → (F r ↔ E q)

theorem Settles.read (h : Settles P F E p) (u : Stronger P p q) : F q ↔ E q :=
  h _ u _ (.refl u.1)

theorem Settles.and (h : Settles P F E p) (k : Settles P G H p) :
    Settles P (fun x => F x ∧ G x) (fun x => E x ∧ H x) p :=
  fun _ m _ t => and_congr (h _ m _ t) (k _ m _ t)

theorem Settles.neg (h : Settles P F E p) :
    Settles P (Deny P F) (fun q => ¬E q) p := by
  intro q l r m
  exact ⟨fun k v => k ⟨_,m.1,.refl _,(h _ l _ m).mpr v⟩,
    fun k ⟨s,a,b,v⟩ => k ((h _ l _ (m.trans ⟨a,b⟩)).mp v)⟩

theorem Settles.atom (k : Persistent P F) (u : mem p P) (d : Decided P F p) :
    Settles P F F p :=
  fun _ l _ m => (d.fixed k u (l.trans m)).trans (d.fixed k u l).symm

theorem Settles.up (h : Settles P F E p) (e : Sub p q) : Settles P F E q :=
  fun _ a => h _ ⟨a.1,e.trans a.2⟩

theorem Decision.and_dense (P : Obj D) {X : Type} {A : X → Prop} {H : X → Obj D → Prop}
    (k : ∀ x, A x → Persistent P (H x)) :
    Persistent P (fun p => ∃ x, A x ∧ H x p) :=
  fun _ m ⟨x,d,h⟩ _ t => ⟨x,d,k _ d _ m h _ t⟩

variable [Adequate D]
variable {X : Type} {τ : Input D X} {L : X → Obj D → Prop}

theorem plain_deny (u : W.has P) (l : Plain W (extra τ) (fun w => L w.1 w.2)) :
    Plain W (extra τ) (fun w => Deny P (L w.1) w.2) := by
  let p := Mark.snd W τ
  refine Plain.neg (Plain.existsPart false (Mark.const u) ?_)
  intro Y υ π m q k
  exact (sub_plain (m.pull p) k).and (l.comp (((Subst.fst W τ).trans m).bind k))

theorem plain_positive (u : W.has P) (l : Plain W (extra τ) (fun w => L w.1 w.2)) :
    Plain W (extra τ) (fun w => Positive P (L w.1) w.2) :=
  (plain_deny (L:=fun x => Deny P (L x)) u (plain_deny u l)).congr fun _ => double_deny _ _ _

theorem plain_decided (u : W.has P) (l : Plain W (extra τ) (fun w => L w.1 w.2)) :
    Plain W (extra τ) (fun w => Decided P (L w.1) w.2) := l.or (plain_deny u l)

theorem decide (s : Setting W a μ) (u : W.has P) (v : Sub P a) (k : Track W a τ)
    (l : Plain W (extra τ) (fun w => L w.1 w.2))
    (h : ∀ x, WithinSet a τ x → Persistent P (L x)) :
    Achievable W a μ P (Meets a P τ (fun x => Decided P (L x))) :=
  k.achieve s u v (plain_decided u l)
    (fun _ m => decided_persistent (h _ m)) (fun _ _ => decided_dense _ _)

#print axioms decide
#print axioms Settles.neg
end GapStudy.ThreeSort.Local.Obj
