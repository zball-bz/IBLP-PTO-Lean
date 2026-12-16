import KPLevels.Key

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def Square (V : Relation U) (c b : U) :=
  ∀ z, Mem V z b ↔ ∃ x, Mem V x c ∧ ∃ y, Mem V y c ∧ Graph.Pair V z x y

def Mark (V : Relation U) (c g s z : U) :=
  ∃ x, Mem V x c ∧ ∃ y, Mem V y c ∧ Graph.Pair V z x y ∧ Win V c g s x y

def TableStep (V : Relation U) (c g b s t : U) :=
  Sub V t b ∧ ∀ z, Mem V z b → (Mem V z t ↔ Mark V c g s z)

theorem check_Mark [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1)
    (a2 : Term Γ f2) (a3 : Term Γ f3) :
    Def V Γ (fun z => Mark V (f0 z) (f1 z) (f2 z) (f3 z)) := by unfold Mark;kp_form

theorem check_TableStep [Nonempty U] (a0 : Term Γ f0) (a1 : Term Γ f1) (a2 : Term Γ f2)
    (a3 : Term Γ f3) (a4 : Term Γ f4) :
    Def V Γ (fun z => TableStep V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold TableStep;kp_form

namespace TableStep
variable (M : KP V)

include M in
theorem make [Nonempty U] (c g b s : U) : ∃t, TableStep V c g b s t := by
  obtain ⟨t,h⟩ := M.separate b (P:=fun z => Mark V c g s z) (by kp_form)
  exact ⟨t,fun z l => ((h z).mp l).1,fun z l => (h z).trans (and_iff_right l)⟩

theorem fixed (p : TableStep V c g b s t) (x : U) :
    Mem V x t ↔ Mem V x b ∧ Mark V c g s x :=
  ⟨fun h => ⟨p.1 _ h,(p.2 _ (p.1 _ h)).mp h⟩,fun ⟨m,v⟩ => (p.2 _ m).mpr v⟩

include M
theorem single (p : TableStep V c g b s t) (q : TableStep V c g b s u) : t=u :=
  M.facts.ext _ _ fun z => (p.fixed z).trans (q.fixed z).symm

theorem entry (p : TableStep V c g b s t) (h : Square V c b)
    (i : Mem V x c) (j : Mem V y c) : Graph.Entry V t x y ↔ Win V c g s x y := by
  constructor
  · rintro ⟨z,l,q⟩
    obtain ⟨_,u,_,v,_,k,e⟩ := (p.fixed _).mp l
    obtain ⟨rfl,rfl⟩ := q.injective k
    exact e
  intro w
  have q := M.facts.pair_spec x y
  exact ⟨_,(p.fixed _).mpr ⟨(h _).mpr ⟨_,i,_,j,q⟩,_,i,_,j,q,w⟩,q⟩

variable [Nonempty U]
theorem produces (p : TableStep V c g b s t) (h : Square V c b)
    (d : Chooses V c s) (k : Key V c g s r x y z) : Present V c t z := by
  obtain ⟨a,e⟩ := M.facts.double z z
  have m := (e _).mpr (.inl rfl)
  obtain ⟨u,l,v,q⟩ := d.source M (g:=g) (b:=a) ⟨r,x,y,z,m,k⟩
  have k : u=z := ((e _).mp l).elim id id
  subst u
  exact ⟨v,(p.entry M h v v).mpr (q _ m)⟩

theorem lift (p : TableStep V c g b s t) (h : Square V c b) (R : Resource V c g)
    (d : Chooses V c s) : Chooses V c t := by
  constructor
  · intro x i y j q l
    exact Win.same R d ((p.entry M h i j).mp q) ((p.entry M h j i).mp l)
  rintro a ⟨z,i,v,m⟩
  obtain ⟨r,_,x,_,y,_,k,_⟩ := (p.entry M h i i).mp v
  obtain ⟨u,l,v,q⟩ := d.source M (g:=g) (b:=a) ⟨r,x,y,z,m,k⟩
  exact ⟨u,v,(p.entry M h v v).mpr (q _ l),l,
    fun _ w _ t => (p.entry M h v w).mpr (q _ t)⟩

#print axioms lift
end TableStep
end
end GapStudy.Separation
