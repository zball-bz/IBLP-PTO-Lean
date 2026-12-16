import ZThree.LabChoose

/-! Decoders for ordered pairs and object-valued finite tables. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {u w g : Obj D} {f : Obj D → Obj D}

noncomputable section

def fstOf (z : Obj D) := pick z (fun x => ∃ y, before y z ∧ z=pair x y)
def sndOf (z : Obj D) := pick z (fun y => ∃ x, before x z ∧ z=pair x y)
def valOf (g i : Obj D) := pick g (At g i)
def getN (g : Obj D) (i : M.N) := valOf g (natObj D i)

@[simp] theorem fst_pair (u w : Obj D) : fstOf (pair u w)=u := by
  refine picked ⟨(before_pair _ _).1,⟨_,(before_pair _ _).2,rfl⟩,?_⟩
  exact fun _ _ ⟨_,_,e⟩ => (pair_injective e).1.symm
@[simp] theorem snd_pair (u w : Obj D) : sndOf (pair u w)=w := by
  refine picked ⟨(before_pair _ _).2,⟨_,(before_pair _ _).1,rfl⟩,?_⟩
  exact fun _ _ ⟨_,_,e⟩ => (pair_injective e).2.symm

theorem val_unique (m : At g u w) (s : ∀ z, At g u z → z=w) : valOf g u=w :=
  picked ⟨m.bounds.2,m,fun _ _ => s _⟩

theorem val_of_graph {A : Obj D} (h : GraphOf A f g) (e : mem u A) :
    valOf g u=f u :=
  val_unique (h.read.mpr ⟨e,rfl⟩) fun _ t => (h.read.mp t).2.symm

theorem val_of_segment {a : Obj D} (h : Branch.Segment a g) (e : At g u w) :
    valOf g u=w := val_unique e fun _ t => h.unique t e

theorem val_default (j : ¬HasRow g u) : valOf g u=top D :=
  pick_iff.mpr (.inr ⟨fun ⟨_,l,r⟩ => j ⟨_,l,r.2.1⟩,rfl⟩)

theorem val_prior (g u : Obj D) : before (valOf g u) g ∨ top D=valOf g u :=
  picked_bound _ _

theorem fst_prior (g : Obj D) : before (fstOf g) g ∨ top D=fstOf g := picked_bound _ _
theorem snd_prior (g : Obj D) : before (sndOf g) g ∨ top D=sndOf g := picked_bound _ _

theorem Datum.first (p : Datum H τ x) : Datum H τ (fun z => fstOf (x z)) := by
  refine p.choose (F:=fun z a => ∃ b, Obj.before b (x z) ∧ x z=Obj.pair a b) ?_
  intro Y υ π m a k
  refine Rigid.exPart true (p.comp m) ?_
  intro Z κ ρ l b s
  exact Rigid.eq (p.comp (m.trans l)) ((k.comp l).pair s)

theorem Datum.second (p : Datum H τ x) : Datum H τ (fun z => sndOf (x z)) := by
  refine p.choose (F:=fun z b => ∃ a, Obj.before a (x z) ∧ x z=Obj.pair a b) ?_
  intro Y υ π m b k
  refine Rigid.exPart true (p.comp m) ?_
  intro Z κ ρ l a s
  exact Rigid.eq (p.comp (m.trans l)) (s.pair (k.comp l))

theorem Datum.val (p : Datum H τ x) (k : Datum H τ y) :
    Datum H τ (fun z => valOf (x z) (y z)) :=
  p.choose (F:=fun z => At (x z) (y z)) fun _ m _ a => Rigid.entry (p.comp m) (k.comp m) a

theorem Datum.fetch (p : Datum H τ x) (k : Numeric H τ a) :
    Datum H τ (fun z => getN (x z) (a z)) := p.val k

theorem closed_data {S : Space D} (k : counts D < S) (m : Inside S g)
    (h : before u g ∨ top D=u) : Inside S u :=
  h.elim m.before (fun e => e ▸ (inside_ordinal.mpr k).down (nat_mem _ _))

end
#print axioms Datum.first
#print axioms Datum.val
end GapStudy.ThreeSort.Local.Obj.Lab
