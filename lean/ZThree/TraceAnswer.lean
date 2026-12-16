import ZThree.TracePrefix

/-! Prepending an actual permitted challenge to a failed trace.
This proves persistence for every legal reply. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {S : Space D} {v : Generic W K P} {θ : Query} {c r f : Obj D} {k : M.N}

theorem state_inside (o : counts D < S) (p : Inside S w) (i : M.N) :
    Inside S (state w i) := by
  have y := closed_data o (closed_data o p (fst_prior _)) (snd_prior _)
  exact closed_data o (closed_data o y (fst_prior _)) (val_prior _ _)

theorem stamp_inside (l : Limit S) (o : counts D < S) (m : Inside S d) (a : Inside S u)
    (q : Inside S w) (n : M.N) :
    Inside S (stamp n d k u (states w) (events w) (invoice t (calls w) d k u)) := by
  have y := closed_data o (closed_data o q (fst_prior _)) (snd_prior _)
  exact stamp_in l o m a (closed_data o y (fst_prior _)) (closed_data o y (snd_prior _))
    (invoice_in t l o (closed_data o q (snd_prior _)) a)

theorem playback_extend (e : ExtendsTrace t w s) (h : Playback t v G θ c r w)
    (l : depth s=D.B.succ (depth w)) (j : ChallengeAt t v G θ s (depth s))
    (m : Update t v c r (state s (depth s)) (block s (depth s)) (supplier s (depth s))
      (state w (depth w))) : Playback t v G θ c r s := by
  intro n p
  have k := (lt_next A n (depth w)).mp (by rwa [l] at p)
  rcases k.eq_or_lt with h'|h'
  · have y : n+1=depth s := (add_one A n).trans ((congrArg (A).raw.S h').trans l.symm)
    erw [y,(e.2 n k).1,h']
    exact ⟨j,m⟩
  exact e.playback h _ h'

theorem Win.after (e : Win v G θ c r d) (p : Plays t H v θ)
    (a : Requested t v G θ c d k u) (b : Obj.before s c) (q : Update t v c r d k u s) :
    Win v G θ c r s := by
  refine ⟨e.present,(p.read e.present e.space.selected e.slot b).mpr ⟨q.result,?_⟩⟩
  rintro ⟨w,m,k',r'⟩
  obtain ⟨S,rfl,l,o⟩ := e.space.selected.stage
  let y := stamp (D.B.succ (depth w)) d k u (states w) (events w) (invoice t (calls w) d k u)
  have i : Obj.before y (ordinal S) := (before_ordinal _ _).mpr (stamp_inside l o
    ((before_ordinal _ _).mp e.before) ((before_ordinal _ _).mp (e.supplier p a))
    ((before_ordinal _ _).mp m) _)
  have h : ExtendsTrace t w y := extends_stamp rfl (invoice_sub _ _ _ _)
  have d' : state y (depth y)=d := by rw [show depth y=_ from stamp_depth];exact stamp_state
  have g : block y (depth y)=k := by rw [show depth y=_ from stamp_depth];exact stamp_block
  have s' : Lab.supplier y (depth y)=u := by rw [show depth y=_ from stamp_depth];exact stamp_supplier
  have f : calls y=invoice t (calls w) d k u := stamp_calls
  refine e.safe p i ⟨stamp_encoded,d',playback_extend h k'.2.2.1 stamp_depth ?_ ?_,
    h.lost k'.2.2.2⟩ ?_
  · unfold ChallengeAt
    rw [d',g,s',f]
    exact a.record _
  · rw [d',g,s',k'.2.1];exact q
  rw [f]
  exact a.paid (e.visible p) ((Paid.trace k'.1).mpr r')

theorem Win.answer (e : Win v G θ c r d) (p : Plays t H v θ)
    (a : Requested t v G θ c d k u) :
    ∃ w, Update t v c r d k u w ∧ Win v G θ c r w := by
  obtain ⟨w,b,q⟩ := e.next p a
  exact ⟨w,q,e.after p a b q⟩

#print axioms Win.after
#print axioms Win.answer
end GapStudy.ThreeSort.Local.Obj.Lab
