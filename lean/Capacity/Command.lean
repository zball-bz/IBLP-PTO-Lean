import Capacity.LowerTruth

/-! The outer block accepts a tuple of family names. The innermost
one may also be supplied with a freshly prepared gate table. -/
namespace GapStudy.Refutation
open ThreeSort Scale
variable {C : Scale} {L : Ledger C}

namespace Ledger
variable (L : Ledger C) {w v : C.G.W} {x y : C.Seq}

theorem move_over (f : C.G.Hom w v) (a : L.Args w) (k : ℕ) (p : ℕ → L.F.D w) :
    L.move f (a.over k p) = (L.move f a).over k (L.F.push f p) := Vec.map_over _ _ _ _ _ _

def column (p : ℕ → C.Stream L.F x) (i : ℕ) : ℕ → L.F.D (x.atN i) := fun j => p j i

theorem row_fam (a : L.Names x) (z : C.Stream L.F x) (i : ℕ) :
    L.row (a.fam z) i = (L.row a i).fam (z i) := by
  have t : (fun j => ThreeSort.cons a.c z j i) = ThreeSort.cons (fun j => a.c j i) (z i) := by
    funext j;cases j <;> rfl
  exact congrArg (fun b => Vec.mk (L.row a i).n (L.row a i).r b) t

theorem row_over (a : L.Names x) (k : ℕ) (p : ℕ → C.Stream L.F x) (i : ℕ) :
    L.row (a.over k p) i = (L.row a i).over k (L.column p i) := by
  induction k generalizing a p with
  | zero => rfl
  | succ k ih =>
    rw [Vec.over,Vec.over,ih,L.row_fam]
    rfl

end Ledger

structure System (L : Ledger C) where
  K : Circuit L
  cmd : ℕ → Body → Test L.args

namespace System
variable (U : System L) {x y : C.Seq}

/-- A public positive fact or the output of the innermost gate. -/
def proof (d : Body) : Test L.args := fun {w} a =>
  match d with
  | .base p => ∃ t, U.K.ok (Gate.matrix p).depth (w:=w) (t,a) ∧
      U.K.pos (Gate.matrix p) (w:=w) (t,a)
  | .pi k p => U.cmd k p a

def challenge (k : ℕ) (p : Body) : Test L.args := fun {w} a =>
  ∃ z : ℕ → L.F.D w, U.proof p (a.over k z)

structure Works (m : ℕ) : Prop where
  lower : U.K.Works
  keep (k p) : p.depth ≤ m → Persists L.args (U.cmd k p)
  decide (k p) : p.depth ≤ m →
    Duel C (A:=L.args) (fun {_} _ => True) (U.cmd k p) (U.challenge k p)

variable {m : ℕ} {U}
theorem Works.stable (h : U.Works m) (p : Body) (l : p.depth ≤ m+1) :
    Persists L.args (U.proof p) := by
  cases p with
  | base p =>
    intro w v f a e
    obtain ⟨z,t,b⟩ := e
    exact ⟨U.K.M.map f z,h.lower.keep _ f t,h.lower.transport _ f b⟩
  | pi k p => exact h.keep k p (Nat.le_of_succ_le_succ l)

theorem Works.transport (h : U.Works m) (k : ℕ) (p : Body) (l : p.depth ≤ m+1) :
    Persists L.args (U.challenge k p) := by
  intro w v f a e
  obtain ⟨z,t⟩ := e
  refine ⟨L.F.push f z,?_⟩
  change U.proof p ((L.move f a).over k (L.F.push f z))
  rw [← Ledger.move_over]
  exact h.stable p l f t

theorem Works.base (h : U.Works m) (p : Low) (a : L.Names x) :
    Hit (A:=L.args) (U.proof (.base p)) (L.row a) ↔ L.view.full a (.low p) := by
  let d := Gate.matrix p
  constructor
  · intro e
    apply L.view.full_reg
    intro y f
    obtain ⟨z,g,u⟩ := e f
    let b := L.view.move (thenMap f g) a
    have t (i) : ∃ r, U.K.ok d.depth (w:=z.atN i) (r,L.row b i) ∧
        U.K.pos d (w:=z.atN i) (r,L.row b i) := u i
    choose r v n using t
    have good : U.K.Good d.depth r b := v
    exact ⟨z,g,(Circuit.matrix h.lower p good).mp (At.hit n (h.lower.transport d))⟩
  intro e y f
  obtain ⟨z,g,r,ok⟩ := U.K.prepare h.lower d.depth (L.view.move f a)
  have pos := (Circuit.matrix h.lower p ok).mpr (L.view.full_keep g (L.view.full_keep f e))
  obtain ⟨v,j,t⟩ := Hit.now pos
  have l := ok.keep h.lower j
  refine ⟨v,thenMap g j,?_⟩
  rw [along_comp,along_comp]
  exact fun i => ⟨C.along U.K.M j r i,l i,t i⟩

theorem Works.forbid (h : U.Works m) (k : ℕ) (p : Body) (l : p.depth ≤ m+1) (a : L.Names x) :
    Miss (A:=L.args) (U.challenge k p) (L.row a) ↔
    ∀ ⦃y⦄ (f : C.Arrow x y) (z : ℕ → C.Stream L.F y),
      ¬Hit (A:=L.args) (U.proof p) (L.row ((L.view.move f a).over k z)) := by
  rw [miss_of_at (h.transport k p l)]
  constructor
  · intro s y f z e
    obtain ⟨v,g,t⟩ := e.now
    apply s (thenMap f g)
    intro i
    have d := t i
    rw [← Ledger.row_move,Worlds.move_over,Ledger.row_over] at d
    rw [along_comp]
    exact ⟨L.column (L.view.F.push g z) i,d⟩
  intro s y f t
  have d (i) : ∃ z, U.proof p ((L.row (L.view.move f a) i).over k z) := t i
  choose z v using d
  let b : ℕ → C.Stream L.F y := fun j i => z i j
  apply s f b
  apply At.hit _ (h.stable _ l)
  intro i
  rw [Ledger.row_over]
  exact v i

theorem Works.challenge (h : U.Works m) (k : ℕ) (p : Body) (l : p.depth ≤ m+1)
    (e : ∀ ⦃x⦄ (a : L.Names x),
      Hit (A:=L.args) (U.proof p) (L.row a) ↔ L.view.full a p.form) (a : L.Names x) :
    Miss (A:=L.args) (U.challenge k p) (L.row a) ↔ L.view.full a (Body.pi k p).form := by
  rw [h.forbid k p l,L.view.block_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => not_congr (e _)

theorem Works.truth (h : U.Works m) (p : Body) (l : p.depth ≤ m+1) (a : L.Names x) :
    Hit (A:=L.args) (U.proof p) (L.row a) ↔ L.view.full a p.form := by
  induction p generalizing x a with
  | base p => exact h.base p a
  | pi k p ih =>
    have z := Nat.le_of_succ_le_succ l
    have y := z.trans (Nat.le_succ _)
    exact ((h.decide k p z).decide (h.keep k p z) (h.transport k p y)
      (a:=L.row a) (fun _ _ _ => trivial)).trans (h.challenge k p y (fun _ b => ih y b) a)

theorem Works.link (h : U.Works m) (k : ℕ) (p : Body) (l : p.depth ≤ m) (a : L.Names x) :
    Miss (A:=L.args) (U.challenge k p) (L.row a) ↔ L.view.full a (Body.pi k p).form :=
  h.challenge k p (l.trans (Nat.le_succ _)) (fun _ b => h.truth _ (l.trans (Nat.le_succ _)) b) a

#print axioms Works.link
end System
end GapStudy.Refutation
