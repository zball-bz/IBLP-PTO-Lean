import ZThree.Stratum

/-! Cumulative unions of the rows of a height, including its strict
and nonstrict sections. Each row owns the complete membership and
earlier-than columns of the elements it introduces. -/
namespace GapStudy.ThreeSort.Local
open Production Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H : Height B}
    {X : Type} {Γ : Ctx M X}
    {S T : M.R → Prop} {V : M.R → View M}
    {x y i j : M.R}

def below (H : Height B) (i j : M.R) := H.has j ∧ H.lt j i
def through (H : Height B) (i j : M.R) := H.has j ∧ (H.lt j i ∨ j=i)

def aggregate (S : M.R → Prop) (V : M.R → View M) : View M where
  has x := ∃ i, S i ∧ (V i).has x
  mem x y := ∃ i, S i ∧ (V i).mem x y
  lt x y := ∃ i, S i ∧ (V i).lt x y

structure Section (H : Height B) (S : M.R → Prop) : Prop where
  small : Unary (M:=M) S
  inside : ∀ i, S i → H.has i
  lower : ∀ i, S i → ∀ j, below H i j → S j

def SoundOn (H : Height B) (S : M.R → Prop) (V : M.R → View M) :=
  ∀ i, S i → Stratum B (aggregate (below H i) V) (V i)

theorem below_def (H : Height B) (i : M.R) : Unary (M:=M) (below H i) :=
  fun t => (H.has_def t).and (H.lt_def t (Term.const _))

theorem through_def (H : Height B) (i : M.R) : Unary (M:=M) (through H i) :=
  fun t => (H.has_def t).and
    ((H.lt_def t (Term.const i)).or (Simple.eqR t (Term.const i)))

theorem Section.full (H : Height B) : Section H H.has := ⟨H.has_def,fun _ => id,fun _ _ _ v => v.1⟩

theorem Section.before (h : H.has i) : Section H (below H i) :=
  ⟨below_def _ _,fun _ e => e.1,
    fun _ e _ t => ⟨t.1,H.trans t.1 e.1 h t.2 e.2⟩⟩

theorem Section.closed (h : H.has i) : Section H (through H i) := by
  refine ⟨through_def _ _,fun _ e => e.1,?_⟩
  rintro x ⟨a,l|rfl⟩ y t
  · exact ⟨t.1,.inl (H.trans t.1 a h t.2 l)⟩
  exact ⟨t.1,.inl t.2⟩

theorem sound_sub (s : SoundOn H T V) (p : ∀ i, S i → T i) : SoundOn H S V :=
  fun i d => s i (p i d)

namespace Section
variable (p : Section H S) (s : SoundOn H S V)
include p s

theorem birth (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has x) : i=j := by
  rcases H.tri (p.inside _ a) (p.inside _ l) with z|z|z
  · exact ((s _ l).away x ⟨_,⟨p.inside _ a,z⟩,b⟩ m).elim
  · exact z
  exact ((s _ a).away x ⟨_,⟨p.inside _ l,z⟩,m⟩ b).elim

theorem belongs (a : S i) (b : (V i).has y) :
    (aggregate S V).mem x y ↔ (V i).mem x y := by
  refine ⟨?_,fun h => ⟨_,a,h⟩⟩
  rintro ⟨j,l,m⟩
  obtain rfl := p.birth s a b l ((s _ l).bound _ _ m).2
  exact m

theorem prior (a : S i) (b : (V i).has y) :
    (aggregate S V).lt x y ↔ (V i).lt x y := by
  refine ⟨?_,fun h => ⟨_,a,h⟩⟩
  rintro ⟨j,l,m⟩
  obtain rfl := p.birth s a b l ((s _ l).limited _ _ m).2
  exact m

theorem earlier (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has y)
    (h : H.lt i j) : (aggregate S V).lt x y :=
  ⟨j,l,(s _ l).above x y ⟨_,⟨p.inside _ a,h⟩,b⟩ m⟩

theorem time_le (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has y)
    (h : (aggregate S V).lt x y) : H.lt i j ∨ i=j := by
  have e := (p.prior s l m).mp h
  rcases ((s j l).limited x y e).1 with ⟨k,t,q⟩|q
  · obtain rfl := p.birth s a b (p.lower j l k t) q
    exact .inl t.2
  exact .inr (p.birth s a b l q)

theorem includes (q : Section H T) (le : ∀ i, T i → S i) :
    View.Initial (aggregate T V) (aggregate S V) := by
  have t := sound_sub s le
  constructor
  · rintro _ ⟨i,h,d⟩
    exact ⟨_,le _ h,d⟩
  · rintro x y ⟨i,h,d⟩
    exact (q.belongs t h d).trans (p.belongs s (le _ h) d).symm
  rintro x y ⟨i,h,d⟩
  exact (q.prior t h d).trans (p.prior s (le _ h) d).symm

theorem previous (a : S i) : View.Initial (aggregate (below H i) V) (aggregate S V) :=
  p.includes s (Section.before (p.inside _ a)) (p.lower _ a)

theorem trans {z k : M.R} (a : S i) (b : (V i).has x) (l : S j) (m : (V j).has y)
    (t : S k) (n : (V k).has z) (u : (aggregate S V).lt x y) (v : (aggregate S V).lt y z) :
    (aggregate S V).lt x z := by
  rcases p.time_le s a b l m u with e|rfl
  · rcases p.time_le s l m t n v with f|rfl
    · exact p.earlier s a b t n (H.trans (p.inside _ a) (p.inside _ l) (p.inside _ t) e f)
    exact p.earlier s a b t n e
  rcases p.time_le s l m t n v with f|rfl
  · exact p.earlier s a b t n f
  exact ⟨_,a,(s _ a).linear.trans _ _ _ b m n ((p.prior s l m).mp u) ((p.prior s t n).mp v)⟩

end Section
#print axioms Section.includes
#print axioms Section.trans
end GapStudy.ThreeSort.Local
