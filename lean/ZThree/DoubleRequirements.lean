import ZThree.DoublePack

/-! Uniform requirements at one stage. Every earlier stage may
serve as the domain of the bounded definition once it is itself
available as an object in the receiving stage. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}

namespace Frame
variable (A : Frame W)

def Correct (p : Front) (b : Obj D) :=
  A.HoldsBase b → Accurate A.view (A.region b) p

def Produces (k : Kind) (p : Front) (b : Obj D) :=
  A.HoldsBase b → ∀ a, mem a b → Sub a b → Closure A.view (A.region a) (A.region b) k p

theorem correct (s : Prepared W (r+1) K) (p : Front) (h : small (r+1) p) :
    Require W K (r+1) (A.Correct p) := by
  obtain ⟨X,τ,σ,k,v,e⟩ := Fields.pack D W (span p)
  refine (A.accurate s p h k v).weaken ?_
  intro t g m b ρ w
  obtain ⟨x,q,a⟩ := e t _ (A.code_inside b w) b.some
  exact (A.local_iff g.has p ρ).symm.trans ((A.transport _ p a).symm.trans
    ((m x q).trans ((A.transport _ p a).trans (A.full_iff p ρ))))

theorem decoded {k : Kind} {p : Front} {ρ : Env A.view}
    (h : W.has t) (u : W.has b) (l : mem y b)
    (d : A.written t (A.code ρ) k p y) :
    finds (A.region t) (A.region b) ρ k p := by
  have m (x : A.view.Val k) : mem (A.input k x) y ↔ read (A.region t) (ρ.bind k x) p := by
    rw [d.2 _ (A.input_mem x),←A.code_bind,A.local_iff h]
  cases k with
  | num => exact ⟨A.real (Scope.down u l) d.1,trivial,m⟩
  | real => exact ⟨⟨y,Scope.down u l,d.1⟩,l,m⟩

theorem produces (s : Prepared W (r+1) K) (k : Kind) (p : Front) :
    Require W K (r+1) (A.Produces k p) := by
  obtain ⟨X,τ,σ,j,v,e⟩ := Fields.pack D W (span p)
  refine (A.contains s p k j v).weaken ?_
  intro b g m t a i l ρ w
  have u : fixed (A.region b) ρ (span p) := w.mono fun x => l x.val
  obtain ⟨x,q,z⟩ := e b _ (A.code_inside t u) t.some
  obtain ⟨y,l,h⟩ := m x q a i
  exact A.decoded (Scope.down g.has i) g.has l (A.written_transport k p z h)

def req : Request (r+1) → Obj D → Prop
  | .has _ | .inside .. => fun _ => True
  | .accurate _ p _ => A.Correct p
  | .output _ _ _ k p => A.Produces k p

theorem required (w : Prepared W (r+1) K) (u : Request (r+1)) :
    Require W K (r+1) (A.req u) := by
  cases u with
  | has | inside => exact Require.trivial _ _ _
  | accurate i p h => exact A.correct w p h
  | output i j l k p => exact A.produces w k p

theorem combined (w : Prepared W (r+1) K) (l : List (Request (r+1))) :
    Require W K (r+1) (fun t => ∀ a ∈ l, A.req a t) :=
  Require.for_list w.toWorking A.req l (fun i _ => A.required w i)
end Frame
#print axioms Frame.combined
end GapStudy.ThreeSort.Double
