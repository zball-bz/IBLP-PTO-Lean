import ZThree.TraceZero

/-! Preservation of earlier entries after one new step. Failure
at the end of a trace allows the same alternative after adding
extra positive requests, since all old requests remain present.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {θ : Query} {c r L : Obj D} {k : M.N}

def ExtendsTrace (a b : Obj D) :=
  Sub (calls a) (calls b) ∧ ∀ i : (A).N, i ≤ depth a →
    state b i=state a i ∧ block b i=block a i ∧ supplier b i=supplier a i

variable {t}
theorem extends_stamp {n : M.N} (p : n=D.B.succ (depth w)) (h : Sub (calls w) L) :
    ExtendsTrace t w (stamp n d k u (states w) (events w) L) := by
  refine ⟨by rw [stamp_calls];exact h,?_⟩
  intro i q
  refine stamp_facts t ?_
  subst n
  exact (num_lt t _ _).mpr ((lt_next A i (depth w)).mpr q)

theorem ExtendsTrace.past (e : ExtendsTrace t w s)
    {i : (A).N} (p : i ≤ depth w) (h : ChallengeAt t v G θ w i) :
    ChallengeAt t v G θ s i := by
  obtain ⟨a,b,c⟩ := e.2 i p
  unfold ChallengeAt
  rw [a,b,c]
  exact Call.weaken h e.1

theorem ExtendsTrace.lost (e : ExtendsTrace t w s) (h : Lost t v G θ c r w) :
    Lost t v G θ c r s := by
  have f := zero_bound A (depth w)
  obtain ⟨p,q,k⟩ := e.2 _ f
  rcases h with h|⟨u,h⟩
  · exact .inl (by change ¬Good _ _ (state s (0:(A).N));rwa [p])
  refine .inr ⟨e.past f u,?_⟩
  change ¬Answerable t v c r (state s (0:(A).N)) (block s (0:(A).N)) (supplier s (0:(A).N))
  rwa [p,q,k]

theorem ExtendsTrace.playback (e : ExtendsTrace t w s) (h : Playback t v G θ c r w)
    (n : (A).N) (p : n < depth w) :
    ChallengeAt t v G θ s (n+1) ∧
      Update t v c r (state s (n+1)) (block s (n+1)) (supplier s (n+1)) (state s n) := by
  have f := (Arith.Moves.succ_le).mpr p
  obtain ⟨a,b,g⟩ := e.2 _ f
  exact ⟨e.past f (h _ p).1,by erw [a,b,g,(e.2 n p.le).1];exact (h _ p).2⟩

#print axioms ExtendsTrace.lost
#print axioms ExtendsTrace.playback
end GapStudy.ThreeSort.Local.Obj.Lab
