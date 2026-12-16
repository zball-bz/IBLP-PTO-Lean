import GapNext.Recurrence

/-! Two fixed bounded formulas suffice to merge earlier rows and to
write the next one. The finite supports are chosen before any clock
is scheduled. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


def Small₄ (V : ℕ → U → U → Prop) (R : U → U → U → U → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {u v w r : X → U},
    Term Γ u → Term Γ v → Term Γ w → Term Γ r → Def V Γ (fun x => R (u x) (v x) (w x) (r x))

def Move (V : ℕ → U → U → Prop) (a b : U) :=
  Head.Trans V a ∧ ∃ c d t, PacketTower.Below V c b ∧ Truth.RowTest V a d t ∧
    Levels.Def V (Truth.tests V) c a d t

theorem Move.up (H : HeadData V) (p : Move V a b) : PacketTower.Below V a b := by
  obtain ⟨q,c,d,t,s,f,u⟩ := p
  exact fun _ h => s _ ((Step.of_def H q f u).sub H h)

theorem Move.holds (H : HeadData V) (p : Move V a b) (m : Mem V x a) : Mem V a b := by
  obtain ⟨q,c,d,t,s,f,u⟩ := p
  exact s _ ((Step.of_def H q f u).level H m)

theorem Tower.move (S : Tower H P q) (m : Levels.Through V q j) (l : Mem V i j) :
    Move V (S.L i) (S.L j) := by
  obtain ⟨k,t,e⟩ := PacketTower.succ H (m.ord S.ord) l
  have mi : Levels.Through V q i := .inl (m.down S.ord l)
  have mk := Levels.Through.trans S.ord m t
  refine ⟨S.trans mi,S.L k,S.D i,S.T i,?_,S.test mi,S.step e mk⟩
  rcases t with u|rfl
  · exact S.nested u m
  exact fun _ z => z

namespace Recurrence
variable (R : Recurrence H)

theorem collect_small : Small₄ V R.Collect := by
  intro X Γ k u i x a b d e
  refine some_in a ?_
  intro Y Δ π m t l
  exact (R.rank_def (m.term d) l).and
    (exists_mem (m.term b) ((R.correct_def (l.fst id) (Term.snd _ _)).and
      (Def.entry (Term.snd _ _) ((m.term d).fst id) ((m.term e).fst id))))

theorem write_small : Small₄ V R.Write := by
  intro X Γ k u i x a b d e
  refine some_in (.const R.top) ?_
  intro Y Δ π m t l
  exact (through_small (m.term a) l).and
    ((R.rank_def (m.term d) l).and (R.step_def (m.term d) (m.term e) (m.term b)))

def Bits (F : U → U → Prop) (z : U) :=
  ∃ i, Mem V i R.I ∧ ∃ x, Mem V x R.D ∧ Graph.Pair V z i x ∧ F i x

theorem bits_small {G : U → U → U → U → Prop} (s : Small₄ V G)
    {i' a' x' : X → U} (i : Term Γ i') (a : Term Γ a') (x : Term Γ x') :
    Def V Γ (fun j => R.Bits (G (i' j) (a' j)) (x' j)) := by
  refine some_in (.const R.I) ?_
  intro Y Δ π m t h
  refine some_in (.const R.D) ?_
  intro Z Θ ρ e b l
  let u := m.trans e
  exact (PacketTower.pair (u.term x) (e.term h) l).and (s (u.term i) (u.term a) (e.term h) l)

def Placed (G : U → U → U → U → Prop) (B : Finset U) :=
  ∀ a b, Move V a b → (∀ x ∈ B, Mem V x a) →
  ∀ k y, Mem V k a → Mem V y a → ∃ f, Mem V f b ∧ R.Made (G k y) f

theorem place (prod : Window.Products V) {G : U → U → U → U → Prop}
    (s : Small₄ V G) : ∃ B, R.Placed G B := by
  classical
  obtain ⟨p,u⟩ := prod R.I R.D
  let Γ : Set ((U × U) × U → U) := {Prod.snd,fun z => z.1.1,fun z => z.1.2}
  have d : Def V Γ (fun z => R.Bits (G z.1.1 z.1.2) z.2) :=
    R.bits_small s (.inl (.inr (.inl rfl))) (.inl (.inr (.inr rfl))) (.inl (.inl rfl))
  obtain ⟨B,e⟩ := BoundedDef.placement H d
  refine ⟨insert p B,?_⟩
  rintro a b ⟨tr,c,d,t,cb,truth,step⟩ r k y mk my
  have ok : Available V Γ (k,y) a := by
    rintro _ (rfl|rfl|rfl)
    · exact .inl fun _ => rfl
    · exact .inr ⟨_,mk,fun _ => rfl⟩
    exact .inr ⟨_,my,fun _ => rfl⟩
  obtain ⟨g,l,w⟩ := e (k,y) a c d t tr (fun x v => r _ (Finset.mem_insert_of_mem v)) ok truth step
  refine ⟨g,cb _ l,?_⟩
  intro i mi x mx
  constructor
  · rintro ⟨z,m,q⟩
    obtain ⟨_,j,_,v,_,s,h⟩ := (w z).mp m
    obtain ⟨rfl,rfl⟩ := q.injective s
    exact h
  intro h
  obtain ⟨z,q⟩ := Levels.History.pair_exists H i x
  have za := tr _ (r p (Finset.mem_insert_self ..)) _ ((u z).mpr ⟨i,x,mi,mx,q⟩)
  exact ⟨z,(w _).mpr ⟨za,i,mi,x,mx,q,h⟩,q⟩

theorem support (prod : Window.Products V) :
    ∃ B, R.Placed R.Collect B ∧ R.Placed R.Write B := by
  classical
  obtain ⟨a,p⟩ := R.place prod R.collect_small
  obtain ⟨b,q⟩ := R.place prod R.write_small
  exact ⟨a∪b,fun _ _ h t => p _ _ h (fun _ m => t _ (Finset.mem_union_left _ m)),
    fun _ _ h t => q _ _ h (fun _ m => t _ (Finset.mem_union_right _ m))⟩

end Recurrence
#print axioms Tower.move
#print axioms Recurrence.support
end GapStudy.GapNext

