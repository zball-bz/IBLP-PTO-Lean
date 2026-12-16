import KPLevels.ClassReplacement

/-! Lack of an inner rank for a line on the constructible first
uncountable yields a descending sequence in the ambient universe.
The numerical path is defined from the inner bad-point process. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
namespace Core
variable (H : Core V) [Nonempty U] {A R D B G : Obj V}
include H

theorem rank_up (p : Rank (inL V) D R B G) : Rank V D.val R.val B.val G.val := by
  let L := H.class_passage
  refine ⟨(H.same_ord _).mp p.1,
    ⟨(L.onDomain _ _).mp p.2.1.1,(H.onto_abs G B).mp p.2.1.2⟩,?_⟩
  intro x y i j m n
  obtain ⟨l,u,v⟩ := m
  obtain ⟨k,t,r⟩ := n
  obtain ⟨⟨X,rfl⟩,I,rfl⟩ := L.coords (z:=⟨l,G.property.down H.kp u⟩) v
  obtain ⟨⟨Y,rfl⟩,J,rfl⟩ := L.coords (z:=⟨k,G.property.down H.kp t⟩) r
  have q := p.2.2 X Y I J ((L.entry G X I).mpr ⟨_,u,v⟩) ((L.entry G Y J).mpr ⟨_,t,r⟩)
  exact ⟨Subtype.val_inj.trans (q.1.trans Subtype.val_inj.symm),
    (L.entry _ _ _).symm.trans q.2⟩

theorem fall_up (p : Fall (inL V) H.natural D R G) :
    Fall V H.omega D.val R.val G.val := by
  let L := H.class_passage
  have loc {i x} (m : Graph.Entry V G.val i x) : ∃I X : Obj V, I.val=i ∧ X.val=x ∧
      Graph.Entry (inL V) G I X := by
    obtain ⟨t,l,r⟩ := m
    obtain ⟨⟨I,rfl⟩,X,rfl⟩ := L.coords (z:=⟨t,G.property.down H.kp l⟩) r
    exact ⟨I,X,rfl,rfl,(L.entry G I X).mpr ⟨_,l,r⟩⟩
  refine ⟨(L.onDomain _ _).mp p.1,?_,?_⟩
  · intro i x h
    obtain ⟨I,X,rfl,rfl,q⟩ := loc h
    exact p.2.1 _ _ q
  intro i j x y t m n
  obtain ⟨I,X,rfl,rfl,q⟩ := loc m
  obtain ⟨J,Y,rfl,rfl,r⟩ := loc n
  exact (L.entry _ _ _).mp (p.2.2 _ _ _ _ ((L.succ I J).mpr t) q r)

theorem external_path (s : Delta2 V H.omega)
    (q : FirstUncountable (inL V) A H.natural)
    (u : Sub (inL V) D A) (e : Linear (inL V) D R)
    (h : ¬ ∃b g, Rank (inL V) D R b g) : ∃f, Fall V H.omega D.val R.val f := by
  letI : Nonempty (Obj V) := ⟨H.natural⟩
  let M := H.class_kp
  obtain ⟨g,ng⟩ := M.w1_names H.class_vl H.same_numbers q
  have bd : e.order.Bounded A := ⟨q.1,u⟩
  have bad : ∃x, e.order.Bad x := by
    by_contra no
    obtain ⟨b,_,p⟩ := Chain.all_good M bd (fun x t => of_not_not fun k => no ⟨x,t,k⟩)
    exact h ⟨b,Linear.ranked M p⟩
  let P := Chain.descend M bd bad
  obtain ⟨f,ok,range,eq⟩ := H.class_replacement s ng (P.code M H.natural)
    (P.total M H.same_numbers) (P.single M H.same_numbers)
    (fun _ _ m v => u _ (v.ok m).1)
  have loc {i x} (m : Graph.Entry V f i x) :
      ∃ I X : Obj V, I.val=i ∧ X.val=x ∧ Mem (inL V) I H.natural ∧
        P.Value H.natural I X := by
    let I : Obj V := ⟨i,H.natural.property.down H.kp (ok.domain m)⟩
    let X : Obj V := ⟨x,A.property.down H.kp (range _ _ m)⟩
    exact ⟨I,X,rfl,rfl,ok.domain m,(eq I X (ok.domain m)).mp m⟩
  refine ⟨f,ok,?_,?_⟩
  · intro i x m
    obtain ⟨I,X,rfl,rfl,k,t⟩ := loc m
    exact (t.ok k).1
  intro i j x y w m n
  obtain ⟨I,X,rfl,rfl,k,t⟩ := loc m
  obtain ⟨J,Y,rfl,rfl,_,r⟩ := loc n
  have v := t.step M H.same_numbers k ((H.class_passage.succ I J).mpr w) r
  exact (H.class_passage.entry R Y X).mp v.1.2.2

#print axioms external_path
end Core
end
end GapStudy.Separation
