import StrongUpper.Edges

/-! A clock on an old real has an actual ordinal in the old
head. The graph comes from the old minimum scheme applied to
that particular domain, with no external recursion on the clock. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {A : Arena B} {I E J₀ L : B.R} {h g p : B.O} {i₀ j₀ : B.N}

def rank (g : B.O) (i : B.N) := atObj g (B.number i)

def Ranks (A : Arena B) (I E : B.R) (g : B.O) :=
  ∀ i, B.bit i I → ∀ z : B.O, Mem B.rel z (rank g i) ↔
    ∃ j, B.bit j I ∧ Weak.Before A E j i ∧ rank g j=z

def Range (I : B.R) (g p : B.O) :=
  ∀ z, Mem B.rel z p ↔ ∃ i, B.bit i I ∧ rank g i=z

def Shows (A : Arena B) (I E : B.R) (p : B.O) :=
  Weak.Clock A I E ∧ ∃ g, Ranks A I E g ∧ Range I g p

theorem ranking (d : Weak.Clock A I E) : ∃ g, Ranks A I E g := by
  obtain ⟨r,t⟩ := edgeGraph A E
  have h := minimum A t d
  obtain ⟨g,b⟩ := SetRank.graph B.H.model h
  have a (i) (v : B.bit i I) (z : B.O) :
      SetRank.Value B.rel I.val r (B.number i) z ↔ rank g i=z := by
    obtain ⟨u,f⟩ := SetRank.total B.H.model h (x:=B.number i) v
    have q : rank g i=u :=
      pick_is ⟨(b _ _).mpr f,fun x k => SetRank.unique B.H.model h ((b _ _).mp k) f⟩
    exact ⟨fun m => q.trans (SetRank.unique B.H.model h f m),
      fun e => q.symm.trans e ▸ f⟩
  refine ⟨g,?_⟩
  intro i v z
  rw [SetRank.Value.predecessors B.H.model h ((a i v _).mpr rfl)]
  constructor
  · rintro ⟨x,y,l,k⟩
    obtain ⟨j,rfl⟩ := NatPlus.numbers B.H x (I.property _ y)
    exact ⟨j,y,(t j i).mp l,(a j y z).mp k⟩
  rintro ⟨j,u,l,b⟩
  exact ⟨_,u,(t j i).mpr l,(a j u z).mpr b⟩

theorem range_exists (I : B.R) (g : B.O) : ∃ p, Range I g p := by
  have d : Relation B (fun x y => atObj g x=y) :=
    fun _ _ _ _ k l => equal (code_at (object_const g) k) l
  obtain ⟨p,e⟩ := d.replace I.val (fun _ _ => ⟨_,fun _ => eq_comm⟩)
  refine ⟨p,fun z => (e z).trans ?_⟩
  constructor
  · rintro ⟨x,v,t⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers B.H x (I.property _ v)
    exact ⟨i,v,t⟩
  rintro ⟨i,v,t⟩
  exact ⟨B.number i,v,t⟩

theorem shows (d : Weak.Clock A I E) : ∃ p, Shows A I E p := by
  obtain ⟨g,t⟩ := ranking d
  obtain ⟨p,e⟩ := range_exists I g
  exact ⟨p,d,g,t,e⟩

theorem Shows.ordinal (d : Shows A I E p) : Head.Ord B.rel p := by
  obtain ⟨t,g,e,h⟩ := d
  constructor
  · intro x m y l
    obtain ⟨i,u,rfl⟩ := (h _).mp m
    obtain ⟨j,v,_,rfl⟩ := (e _ u _).mp l
    exact (h _).mpr ⟨_,v,rfl⟩
  intro x m y l z k
  obtain ⟨i,u,rfl⟩ := (h _).mp m
  obtain ⟨j,v,b,rfl⟩ := (e _ u _).mp l
  obtain ⟨i',w,c,rfl⟩ := (e _ v _).mp k
  exact (e _ u _).mpr ⟨_,w,t.2.1 _ _ _ w v u c b,rfl⟩

#print axioms ranking
#print axioms Shows.ordinal
end
end GapStudy.GapNext.StrongUpper
