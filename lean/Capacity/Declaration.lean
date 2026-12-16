import Capacity.Command

/-! The authority to read a definition is separate from membership.
The input to the definition is arbitrary and can arrive much later. -/
namespace GapStudy.Refutation
open ThreeSort Scale
variable {C : Scale} {L : Ledger C} {U : System L}

namespace System

def demand (U : System L) (B : Fibre C.G) (k : ℕ) (p : Body) : Test (B.pair L.args) :=
  fun {_} a => U.challenge k p a.2

theorem Works.demand {m : ℕ} (h : U.Works m) (B : Fibre C.G) (k : ℕ) (p : Body)
    (l : p.depth ≤ m) : Persists (B.pair L.args) (U.demand B k p) :=
  fun _ _ g _ e => h.transport k p (l.trans (Nat.le_succ _)) g e
end System

namespace Ledger
variable (L : Ledger C)

def member : Test (L.R.pair L.args) := fun {w} a => L.lower.has (w:=w) (a.2.n 0) a.1
def element : Test (L.F.pair L.args) := fun {_} a => L.upper.has (a.2.r 0) a.1

theorem member_keep : Persists (L.R.pair L.args) L.member :=
  fun _ _ f _ h => L.lower.keep f h

theorem element_keep : Persists (L.F.pair L.args) L.element :=
  fun _ _ f _ h => L.upper.keep f h

end Ledger

structure Declares (U : System L) (m : ℕ) where
  nAuth : ℕ → Body → Test (L.R.pair L.args)
  rAuth : ℕ → Body → Test (L.F.pair L.args)
  nValid (k p) : p.depth ≤ m →
    Duel C (A:=L.R.pair L.args) (nAuth k p) L.member (U.demand L.R k p)
  rValid (k p) : p.depth ≤ m →
    Duel C (A:=L.F.pair L.args) (rAuth k p) L.element (U.demand L.F k p)
  nMake (k p) : p.depth ≤ m → ∀ b, ∃ d, ∀ ⦃w⦄ (a : L.Args w), d ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ x : L.R.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (n : ℕ),
      nAuth k p (w:=u) (L.R.map g x,(L.move g (L.move f a)).number n)
  rMake (k p) : p.depth ≤ m → ∀ b, ∃ d, ∀ ⦃w⦄ (a : L.Args w), d ≤ C.pay w →
    ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧ ∃ x : L.F.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (z : L.R.D u),
      rAuth k p (w:=u) (L.F.map g x,(L.move g (L.move f a)).real z)

namespace Declares
variable {m k : ℕ} {p : Body} (D : Declares U m) {x : C.Seq}

def ReadsN (X : C.Stream L.R x) (a : L.Names x) (k : ℕ) (p : Body) :=
  ∀ i, ∀ ⦃v⦄ (f : C.G.Hom (x.atN i) v) (n : ℕ),
    D.nAuth k p (w:=v) (L.R.map f (X i),(L.move f (L.row a i)).number n)
def ReadsR (X : C.Stream L.F x) (a : L.Names x) (k : ℕ) (p : Body) :=
  ∀ i, ∀ ⦃v⦄ (f : C.G.Hom (x.atN i) v) (z : L.R.D v),
    D.rAuth k p (w:=v) (L.F.map f (X i),(L.move f (L.row a i)).real z)

theorem newN (k : ℕ) (l : p.depth ≤ m) (a : L.Names x) :
    ∃ y, ∃ f : C.Arrow x y, ∃ X, D.ReadsN X (L.view.move f a) k p := by
  obtain ⟨y,f,t⟩ := C.build (x:=x) (fun {i v} h =>
    ∃ X : L.R.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (n : ℕ),
      D.nAuth k p (w:=u) (L.R.map g X,(L.move g (L.move h (L.row a i))).number n)) (by
    intro b
    obtain ⟨d,u⟩ := D.nMake k p l b
    let i := max b d
    obtain ⟨v,f,t⟩ := u (L.row a i) ((Nat.le_max_right _ _).trans (x.enough _))
    exact ⟨i,Nat.le_max_left _ _,v,t.1,f,t.2⟩)
  choose X h using t
  exact ⟨y,f,X,h⟩

theorem newR (k : ℕ) (l : p.depth ≤ m) (a : L.Names x) :
    ∃ y, ∃ f : C.Arrow x y, ∃ X, D.ReadsR X (L.view.move f a) k p := by
  obtain ⟨y,f,t⟩ := C.build (x:=x) (fun {i v} h =>
    ∃ X : L.F.D v, ∀ ⦃u⦄ (g : C.G.Hom v u) (z : L.R.D u),
      D.rAuth k p (w:=u) (L.F.map g X,(L.move g (L.move h (L.row a i))).real z)) (by
    intro b
    obtain ⟨d,u⟩ := D.rMake k p l b
    let i := max b d
    obtain ⟨v,f,t⟩ := u (L.row a i) ((Nat.le_max_right _ _).trans (x.enough _))
    exact ⟨i,Nat.le_max_left _ _,v,t.1,f,t.2⟩)
  choose X h using t
  exact ⟨y,f,X,h⟩

theorem member (h : U.Works m) (l : p.depth ≤ m)
    {X : C.Stream L.R x} {a : L.Names x} (e : D.ReadsN X a k p) :
    L.view.DefinesN (Body.pi k p).form a X := by
  intro y f n
  let b := (L.view.move f a).number n
  let t : C.Stream (L.R.pair L.args) y := fun i => (C.along L.R f X i,L.row b i)
  have v : ∀ ⦃z⦄ (g : C.Arrow y z), At (A:=L.R.pair L.args) (D.nAuth k p)
      (C.along (L.R.pair L.args) g t) := by
    intro z g i
    have u := e _ (C.G.comp (f.app (g.ix i)) (g.app i)) (n (g.ix i))
    change D.nAuth k p (w:=z.atN i) (L.R.map (C.G.comp _ _) _,
      (L.args.map (C.G.comp _ _) _).number _) at u
    rw [Fibre.two,Fibre.two] at u
    change D.nAuth k p (w:=z.atN i) (_,L.move (g.app i) (L.row ((L.view.move f a).number n) (g.ix i)))
    rw [Ledger.row_number,Circuit.moveN]
    exact u
  exact ((D.nValid k p l).decide L.member_keep (h.demand L.R k p l) v).trans (h.link k p l b)

theorem element (h : U.Works m) (l : p.depth ≤ m)
    {X : C.Stream L.F x} {a : L.Names x} (e : D.ReadsR X a k p) :
    L.view.DefinesR (Body.pi k p).form a X := by
  apply L.view.raw_defines
  intro y f r
  let b := (L.view.move f a).real r
  let t : C.Stream (L.F.pair L.args) y := fun i => (C.along L.F f X i,L.row b i)
  have v : ∀ ⦃z⦄ (g : C.Arrow y z), At (A:=L.F.pair L.args) (D.rAuth k p)
      (C.along (L.F.pair L.args) g t) := by
    intro z g i
    have u := e _ (C.G.comp (f.app (g.ix i)) (g.app i)) (C.along L.R g r i)
    change D.rAuth k p (w:=z.atN i) (L.F.map (C.G.comp _ _) _,
      (L.args.map (C.G.comp _ _) _).real _) at u
    rw [Fibre.two,Fibre.two] at u
    change D.rAuth k p (w:=z.atN i) (_,L.move (g.app i) (L.row ((L.view.move f a).real r) (g.ix i)))
    rw [Ledger.row_real,Circuit.moveR]
    exact u
  exact ((D.rValid k p l).decide L.element_keep (h.demand L.F k p l) v).trans (h.link k p l b)

end Declares
end GapStudy.Refutation
