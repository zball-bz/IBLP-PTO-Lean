import KPLevels.RealLower

/-! Finite-dimensional addresses with both internal syntax
counters. Their order and their injective realization in the
old carrier are bounded-definable, uniformly in the dimension. -/
namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder

def key (H : HeadData V) (p : Phase H k) (z : Old V) :=
  pack H ((ofLex p).1,pair H (old H (ofLex (ofLex p).2).1)
    (pair H (old H (ofLex (ofLex p).2).2) z))

theorem key_inj {i j : Phase H k} {u v : Old V} (e : key H i u = key H j v) :
    i=j ∧ u=v := by
  obtain ⟨r,b⟩ := Prod.mk.inj (NameCode.pack_inj H k e)
  obtain ⟨m,q⟩ := pair_inj b
  obtain ⟨n,t⟩ := pair_inj q
  exact ⟨ofLex.injective (Prod.ext r (ofLex.injective (Prod.ext
    (OldInduction.old_inj _ m) (OldInduction.old_inj _ n)))),t⟩

theorem key_def {i : X → Phase H k} {z y : X → Old V}
    (a : TermPhase H Γ i) (l : Term Γ (fun x => (z x).val))
    (w : Term Γ (fun x => (y x).val)) :
    Def V Γ (fun x => key H (i x) (z x) = y x) := by
  let B : OldDef.Base := ⟨U,V,H⟩
  let Y := fun C => OldDef.At k C × OldDef.Obj C × OldDef.Obj C
  let Δ := NameCode.scope (X:=Y) B Γ (fun x => (i x,z x,y x))
  have m : OldDef.Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have u : OldDef.Term Δ (fun _ x => x.2.1) := l
  have v : OldDef.Term Δ (fun _ x => x.2.2) := w
  have r := pair_graph m.left.graph (pair_graph m.right.graph u.graph)
  have f := NameCode.nest_graph (t:=fun _ x => ofLex (ofLex (ofLex x.1).1).2) m.stage.rest r
  exact NameCode.applyAt ((pair_graph m.stage.first.graph f).eq v.graph)

def slot (H : HeadData V) (p : Phase H k) := key H p (NatPlus.wObj H)

theorem slot_inj (H : HeadData V) (k : ℕ) : Injective (slot (k:=k) H) :=
  fun _ _ e => (key_inj e).1

theorem slot_def {i : X → Phase H k} {y : X → Old V}
    (a : TermPhase H Γ i) (w : Term Γ (fun x => (y x).val)) :
    Def V Γ (fun x => slot H (i x) = y x) :=
  key_def (z:=fun _ => NatPlus.wObj H) a (.const _) w

theorem slot_mem {i : X → Phase H k} {y : X → U}
    (a : TermPhase H Γ i) (w : Term Γ y) :
    Def V Γ (fun x => (slot H (i x)).val=y x) := by
  have h : Def V Γ (fun x => ∃ t : Old V, slot H (i x)=t ∧ t.val=y x) := by
    refine HullTriangle.exOld H ?_
    intro Y Δ π m t l
    exact (slot_def (i:=i∘π) (y:=t) (a.comp π m) l).and (Def.eq l (m.term w))
  exact h.congr fun _ => by simp

theorem lt_def {p q : X → Phase H k}
    (a : TermPhase H Γ p) (b : TermPhase H Γ q) :
    letI := Canonical.numOrder H
    Def V Γ (fun x => p x < q x) := by
  letI := Canonical.numOrder H
  have u : Input H Γ (fun x => (ofLex (p x)).1) := ⟨a.lead,a.ords⟩
  have v : Input H Γ (fun x => (ofLex (q x)).1) := ⟨b.lead,b.ords⟩
  refine (((NameCode.lt_ambient u v).or ((index_eq u v).and
    ((Def.mem a.depth b.depth).or (((Def.eq a.depth b.depth).and
      (Def.mem a.slot b.slot)))))).congr fun x => ?_)
  conv_rhs => rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  conv_rhs => rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr Subtype.val_inj Iff.rfl)

def Recognized (H : HeadData V) (P : Phase H k → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → Phase H k), TermPhase H Γ i →
    Def V Γ (fun x => P (i x))

theorem least {P : Phase H k → Prop}
    (d : Recognized H P) (h : ∃ i, P i) :
    letI := Canonical.numOrder H
    ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  letI := Canonical.numOrder H
  let Q := fun i m n => P (toLex (i,toLex (m,n)))
  have f : Readable H k (fun i => ∃ m n, Q i m n) := by
    intro X Γ i e u
    have g : Def V (up (up Γ BoundedDef.nat) BoundedDef.nat)
        (fun z => Q (i z.1.1) z.1.2 z.2) :=
      d _ ⟨(e.fst _).fst _,fun j => ((u j).fst _).fst _,
        (Term.snd _ _).fst _,.snd _ _⟩
    exact (g.ex (BoundedDef.numbers H)).ex (BoundedDef.numbers H)
  obtain ⟨p,v⟩ := h
  obtain ⟨i,t,m⟩ := least_address (P:=fun i => ∃ m n, Q i m n) f
    ⟨(ofLex p).1,(ofLex (ofLex p).2).1,(ofLex (ofLex p).2).2,v⟩
  have l : Def V {fun x : Reduct.Num V => x.val} (fun u => ∃ v, Q i u v) := by
    have z : Def V (up {fun x : Reduct.Num V => x.val} BoundedDef.nat)
        (fun y => Q i y.1 y.2) :=
      d _ ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),(show Term {BoundedDef.nat (V:=V)}
        BoundedDef.nat from .inl rfl).fst _,.snd _ _⟩
    exact z.ex (BoundedDef.numbers H)
  obtain ⟨a,g,r⟩ := choose_min H (BoundedDef.numbers H) l t
  have w : Def V {fun x : Reduct.Num V => x.val} (Q i a) :=
    d _ ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),Term.const a.val,.inl rfl⟩
  obtain ⟨b,s,n⟩ := choose_min H (BoundedDef.numbers H) w g
  refine ⟨_,s,?_⟩
  rintro j p v
  rcases Prod.Lex.lt_iff.mp p with e|⟨e,t⟩
  · exact m _ e ⟨(ofLex (ofLex j).2).1,(ofLex (ofLex j).2).2,v⟩
  have t0 : Q (ofLex j).1 (ofLex (ofLex j).2).1 (ofLex (ofLex j).2).2 := v
  rw [show (ofLex j).1=i from e] at t0
  rcases Prod.Lex.lt_iff.mp t with h|⟨h,k⟩
  · exact r _ h ⟨_,t0⟩
  rw [show (ofLex (ofLex j).2).1=a from h] at t0
  exact n _ k t0

#print axioms key_def
#print axioms least
end
end GapStudy.Phases
