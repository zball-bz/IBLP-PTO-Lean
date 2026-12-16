import Capacity.Duel
import Capacity.Gate

/-! A fixed set of available gate positions can accept arbitrary lower
arguments. The positions must be set up after the free family names. -/
namespace GapStudy.Refutation
open ThreeSort Scale OneY.PairPTO.ACA
variable {C : Scale} {L : Ledger C}

abbrev Persists {S : Site} (A : Fibre S) (P : Test A) := A.Stable (@P)

structure Circuit (L : Ledger C) where
  M : Fibre C.G
  ok : ℕ → Test (M.pair L.args)
  lab : Gate → Test (M.pair L.args)

namespace Circuit
variable (K : Circuit L) {w v : C.G.W} {x y : C.Seq}

abbrev input := K.M.pair L.args
abbrev AtW (w : C.G.W) := K.M.D w × L.Args w

def pos (p : Gate) : Test K.input := fun {w} a =>
  match p with
  | .eq i j => a.2.n i = a.2.n j
  | .rel k i j => standard k (a.2.n i) (a.2.n j)
  | .mem i j => L.lower.has (w:=w) (a.2.n i) (a.2.r j)
  | .elem i j => L.upper.has (a.2.r i) (a.2.c j)
  | _ => K.lab p a

def challenge (p : Gate) : Test K.input := fun {w} a =>
  match p with
  | .nand p q => K.pos p a ∧ K.pos q a
  | .bar .num p => ∃ z : ℕ, K.pos p (w:=w) (a.1,a.2.number z)
  | .bar .real p => ∃ z : L.R.D w, K.pos p (w:=w) (a.1,a.2.real z)
  | _ => False

structure Works : Prop where
  mark {d e w} {a : K.AtW w} : K.ok d a → e ≤ d → K.ok e a
  newN {d w} {a : K.AtW w} : K.ok d a → ∀ n, K.ok d (w:=w) (a.1,a.2.number n)
  newR {d w} {a : K.AtW w} : K.ok d a → ∀ z, K.ok d (w:=w) (a.1,a.2.real z)
  prepare : ∀ d b, ∃ k, ∀ ⦃w⦄ (a : L.Args w), k ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ z, K.ok d (w:=v) (z,L.move f a)
  keep (d) : Persists K.input (K.ok d)
  transport (p) : Persists K.input (K.pos p)
  solve (p) : 0 < p.depth → Duel C (A:=K.input) (K.ok p.depth) (K.pos p) (K.challenge p)

theorem moveN (n : ℕ) (f : C.G.Hom w v) (a : L.Args w) :
    L.move f (a.number n) = (L.move f a).number n := rfl

theorem moveR (z : L.R.D w) (f : C.G.Hom w v) (a : L.Args w) :
    L.move f (a.real z) = (L.move f a).real (L.R.map f z) := by
  simp [Ledger.move,Vec.map,Vec.real]

theorem challenge_keep (h : K.Works) (p : Gate) : Persists K.input (K.challenge p) := by
  intro w v f a e
  cases p with
  | nand p q => exact ⟨h.transport _ f e.1,h.transport _ f e.2⟩
  | bar k p =>
    cases k
    · obtain ⟨n,b⟩ := e
      exact ⟨n,h.transport _ f b⟩
    obtain ⟨z,b⟩ := e
    refine ⟨L.R.map f z,?_⟩
    change K.pos p (w:=v) (K.M.map f a.1,(L.move f a.2).real (L.R.map f z))
    rw [← moveR]
    exact h.transport _ f b
  | _ => exact False.elim e

def pack (t : C.Stream K.M x) (a : L.Names x) : C.Stream K.input x :=
  fun i => (t i,L.row a i)

def Good (d : ℕ) (t : C.Stream K.M x) (a : L.Names x) :=
  At (A:=K.input) (K.ok d) (K.pack t a)

def Proves (p : Gate) (t : C.Stream K.M x) (a : L.Names x) :=
  Hit (A:=K.input) (K.pos p) (K.pack t a)

@[simp] theorem pack_move (f : C.Arrow x y) (t : C.Stream K.M x) (a : L.Names x) :
    K.pack (C.along K.M f t) (L.view.move f a) = C.along K.input f (K.pack t a) := rfl

theorem prepare (h : K.Works) (d : ℕ) (a : L.Names x) :
    ∃ y, ∃ f : C.Arrow x y, ∃ t, K.Good d t (L.view.move f a) := by
  obtain ⟨y,f,s⟩ := C.build (x:=x) (fun {i v} g =>
    ∃ z, K.ok d (w:=v) (z,L.move g (L.row a i))) (by
    intro n
    obtain ⟨k,l⟩ := h.prepare d n
    let i := max k n
    obtain ⟨u,g,b,c⟩ := l (L.row a i) ((Nat.le_max_left _ _).trans (x.enough _))
    exact ⟨i,Nat.le_max_right _ _,u,b,g,c⟩)
  choose t z using s
  exact ⟨y,f,t,z⟩

variable {K} {t : C.Stream K.M x} {a : L.Names x} {d e : ℕ}

theorem Good.drop (g : K.Good d t a) (h : K.Works) (l : e ≤ d) : K.Good e t a :=
  fun i => h.mark (g i) l

theorem Good.keep (g : K.Good d t a) (h : K.Works) (f : C.Arrow x y) :
    K.Good d (C.along K.M f t) (L.view.move f a) :=
  At.keep g (h.keep _) f

theorem Good.number (g : K.Good d t a) (h : K.Works) (n : ℕ → ℕ) :
    K.Good d t (a.number n) := by
  intro i
  rw [pack,L.row_number]
  exact h.newN (g i) _

theorem Good.real (g : K.Good d t a) (h : K.Works) (z : C.Stream L.R x) :
    K.Good d t (a.real z) := by
  intro i
  rw [pack,L.row_real]
  exact h.newR (g i) _

theorem decide (h : K.Works) {p : Gate} (g : K.Good p.depth t a) (l : 0 < p.depth) :
    K.Proves p t a ↔ Miss (A:=K.input) (K.challenge p) (K.pack t a) :=
  (h.solve p l).decide (h.transport p) (K.challenge_keep h p) fun _ f => g.keep h f

#print axioms decide
end Circuit
end GapStudy.Refutation
