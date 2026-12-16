import GapBridge.FinitePrice
import OneYTruth.Gap.CompNumeric

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompEquivalent, CompGood, CompMove, CompDispatch, CompLaw.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Labels compare on free names only. This is used when a binder is
instantiated with a new witness and the previous value of the bound
slot is outside the shared prefix of the two environments. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function
variable {K r m k L : ℕ} {X : Type} {f g : X → X}
  {v u z : Store K r m X} {p : F K r m}

def Agree (p : F K r m) (v u : Store K r m X) :=
  ∀ s i, p.free s i → get v s i = get u s i

theorem Agree.refl (p : F K r m) (v : Store K r m X) : Agree p v v :=
  fun _ _ _ => rfl

theorem Agree.symm (h : Agree p v u) : Agree p u v := fun s i l => (h s i l).symm

theorem Agree.trans (h : Agree p v u) (l : Agree p u z) : Agree p v z :=
  fun s i a => (h s i a).trans (l s i a)

theorem Agree.map (h : Agree p v u) (f : X → X) :
    Agree p (Store.map f v) (Store.map f u) := by
  intro s i l
  have eq := congrArg (next f s) (h s i l)
  cases s <;> exact eq

theorem Agree.write {s : Kind} {i : ℕ} (h : Agree (.all s i p) v u)
    (a : Arg (Real K r m X) X s) : Agree p (put v s i a) (put u s i a) := by
  intro t j l
  by_cases e : s = t ∧ j = i
  · obtain ⟨rfl,rfl⟩ := e
    rw [get_put,get_put]
  have eq := h t j ⟨fun d g => e ⟨d.symm,g⟩,l⟩
  cases t <;> cases s <;> simp only [get,put,true_and] at * <;>
    first | exact eq | rw [update_of_ne e,update_of_ne e]; exact eq

inductive Same : Tag K r m X → Tag K r m X → Prop where
  | atom (t) : Same t t
  | imp {M v u p q} : Agree (.imp p q) v u → Same (.imp M v p q) (.imp M u p q)
  | all {M v u s i p} : Agree (.all s i p) v u → Same (.all M v s i p) (.all M u s i p)

namespace Same
variable {t l a : Tag K r m X}

theorem symm (h : Same t l) : Same l t := by
  cases h with
  | atom => exact .atom _
  | imp h => exact .imp h.symm
  | all h => exact .all h.symm

theorem trans (h : Same t l) (b : Same l a) : Same t a := by
  cases h with
  | atom => exact b
  | imp h =>
    cases b with
    | atom => exact .imp h
    | imp b => exact .imp (h.trans b)
  | all h =>
    cases b with
    | atom => exact .all h
    | all b => exact .all (h.trans b)

theorem map (h : Same t l) (f : X → X) : Same (t.map f) (l.map f) := by
  cases h with
  | atom => exact .atom _
  | imp h => exact .imp (h.map f)
  | all h => exact .all (h.map f)

theorem charge [LinearOrder X] {D} (h : Same t l) (T : Setup K r m D X)
    (w : T.State) (d) : T.charge w d t = T.charge w d l := by
  cases h <;> rfl
end Same

variable [LinearOrder X] {M : Mode K r X} {sep : X} {w : World L X sep} {x c : X}

theorem Agree.eval {a : Atom K r m} (h : Agree (.atom a) v u) (M : Mode K r X) :
    evalAtom M v a = evalAtom M u a := by
  have n (i) (p : a.used .num i) : v.num i = u.num i := h .num i p
  have o (i) (p : a.used .ord i) : v.ord i = u.ord i := h .ord i p
  have y (i) (p : a.used .set i) : v.real i = u.real i := h .set i p
  cases a with
  | bot => rfl
  | numEq i j | test _ i j =>
    rw [evalAtom,evalAtom,n i ⟨rfl,.inl rfl⟩,n j ⟨rfl,.inr rfl⟩]
  | mem i j =>
    rw [evalAtom,evalAtom,n i (.inl ⟨rfl,rfl⟩),y j (.inr ⟨rfl,rfl⟩)]
  | same i j | below i j =>
    rw [evalAtom,evalAtom,o i ⟨rfl,.inl rfl⟩,o j ⟨rfl,.inr rfl⟩]
  | legal t =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ ⟨rfl,j,rfl⟩
    rw [evalAtom,evalAtom,e]
  | past s t =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ ⟨rfl,j,.inr rfl⟩
    have g : v.ord ∘ s = u.ord ∘ s := funext fun j => o _ ⟨rfl,j,.inl rfl⟩
    rw [evalAtom,evalAtom,e,g]
  | call i t a =>
    have e : v.ord ∘ t = u.ord ∘ t := funext fun j => o _ (.inl ⟨rfl,j,rfl⟩)
    have z : v.arg a = u.arg a := by
      unfold Val.arg
      congr 1
      · exact funext fun j => n _ (.inr (.inl ⟨rfl,j,rfl⟩))
      · exact funext fun j => y _ (.inr (.inr (.inl ⟨rfl,j,rfl⟩)))
      · exact funext fun j => o _ (.inr (.inr (.inr ⟨rfl,j,rfl⟩)))
    rw [evalAtom,evalAtom,e,z]

theorem Agree.label (h : Agree p v u) (M : Mode K r X) :
    Same (Compact.label M v p) (Compact.label M u p) := by
  cases p with
  | atom a => rw [Compact.label,Compact.label,h.eval M]; exact .atom _
  | imp => exact .imp h
  | all => exact .all h

theorem Prior.fixed (h : Prior w c v p)
    (fix : ∀ x, w.Site x → x < c → f x = x) :
    Agree p (Store.map f v) v := by
  intro s i d
  have l := h _ _ d
  cases s with
  | num => rfl
  | set => exact Real.fixed l fix
  | ord => exact fix _ (World.ordinal l.1) l.2

end OmegaY.PTO.Gap.Comp.Compact

/-!
A contract at a location x quantifies over all future instantiations of
its strict prefix. Every argument in such an instance is below x. This
strict decrease is independent of the syntactic size of a recursive
predicate. No well-foundedness is assumed for the auxiliary calculus.
-/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function
variable {K r m D : ℕ} {X : Type} [LinearOrder X]

def Input.opened (t : Keys K X) (a : Input K r m X) : Store K r m X :=
  ⟨fun i => if l : i < m then a.num ⟨i,l⟩ else 0,
   fun i => if l : i < m then a.real ⟨i,l⟩ else .outside,
   fun i => if l : i < K+1 then t ⟨i,l⟩ else
     if h : i-(K+1) < m then a.ord ⟨i-(K+1),h⟩ else t 0⟩

namespace Setup
variable (T : Setup K r m D X)

def Win (w : T.State) := Answer T.P w.b w.tickets

/-- Actual answer to a single call. The 'member' case is separate
because the payload is a positive witness at the new endpoint. -/
def Consume (w : T.State) (H : Bool → Tag K r m X → Prop) :
    Bool → Tag K r m X → Prop
  | false,t => H true t → T.Win w
  | true,.unit => True
  | true,.empty => T.Win w
  | true,.member n .outside => n ∈ w.tickets
  | true,.member n (.registered c p x num real ord) =>
    T.Edge (T.guard p) c w.b ∧ H true (label .outer ⟨update num x n,real,ord⟩ p)
  | true,.query j t a =>
    H false (label (.localAt j t) (Input.opened t a) (T.sig.body j)) → T.Win w
  | true,.imp M v p q => H true (label M v p) → H false (label M v q) → T.Win w
  | true,.all M v s i p => ∀ z, Live w w.b s z →
      H false (label M (put v s i z) p) → T.Win w

/-- Physical support of a label. Hidden stage coordinates precede
the allocating closure just like the ordinary free names do. -/
def Physical (w : T.State) (x : X) : Tag K r m X → Prop
  | .unit | .empty => True
  | .member _ y => y.live w x
  | .query _ t a => Present w x t ∧ Monotone t ∧
      (∀ i, (a.real i).live w x) ∧ ∀ i, a.ord i ∈ w.ord ∧ a.ord i < x
  | .imp M v p q => Mode.present w x M ∧ Prior w x v (.imp p q)
  | .all M v s i p => Mode.present w x M ∧ Prior w x v (.all s i p)

/-- Existentially forget the choice of unused slots. The tag against
which the contract is checked need only agree on free names. -/
def ClaimAt (w : T.State) (H : X → Bool → Tag K r m X → Prop)
    (d : Bool) (t : Tag K r m X) :=
  ∃ x, w.Site x ∧ T.Physical w x t ∧ T.inWorld w (T.charge w d t) ∧
    T.Edge (T.charge w d t) x w.b ∧ ∃ a, Same a t ∧ H x d a

variable [WellFoundedLT X]

def main (x : X)
    (ih : ∀ z, z < x → T.State → Bool → Tag K r m X → Prop)
    (w : T.State) (d : Bool) (t : Tag K r m X) : Prop :=
  ∀ u f, World.Future T.W w x u f →
    T.Consume u (T.ClaimAt u (fun z d a => if h : z < x then ih z h u d a else False))
      d (t.map f)

noncomputable def Good (x : X) : T.State → Bool → Tag K r m X → Prop :=
  wellFounded_lt.fix (C := fun _ => T.State → Bool → Tag K r m X → Prop) T.main x

def Holds (w : T.State) (d : Bool) (t : Tag K r m X) :=
  T.ClaimAt w (fun x => T.Good x w) d t

def data : Data K r m (Real K r m X) X T.State where
  win := T.Win
  pay n w := T.Pay w (T.ordBudget n)
  ok w v := Ready w w.b v
  name w s a := Live w w.b s a
  has w d v p := T.Holds w d (label .outer v p)

variable {T} {w u : T.State} {x c : X} {d : Bool} {t l : Tag K r m X} {f g : X → X}

theorem good_iff :
    T.Good x w d t ↔ ∀ u f, World.Future T.W w x u f →
      T.Consume u (T.Holds u) d (t.map f) := by
  unfold Good
  rw [WellFounded.fix_eq]
  unfold main
  apply forall_congr'
  intro u
  apply forall_congr'
  intro f
  apply forall_congr'
  intro e
  have h : T.ClaimAt u (fun z d a => if h : z < x then (fun _ : z < x => T.Good z u d a) h else False) =
      T.Holds u := by
    funext d a
    apply propext
    constructor
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
    · rintro ⟨z,site,h,l,r,b,k,t'⟩
      exact ⟨z,site,h,l,r,b,k,by simpa only [dif_pos (r.lt.trans_le e.bound)] using t'⟩
  exact iff_of_eq (congrArg (fun H => T.Consume u H d (t.map f)) h)

theorem Good.move {z} (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) (a : World.Future T.W u (f x) z g) :
    T.Consume z (T.Holds z) d ((t.map f).map g) := by
  rw [Tag.compose]
  exact good_iff.mp h _ _ (e.later s l a)

theorem Good.transport (h : T.Good x w d t) (s : w.Site x) (l : x < c)
    (e : World.Embed T.W w c u f) : T.Good (f x) u d (t.map f) :=
  good_iff.mpr fun _ _ a => h.move s l e a

end Setup
end OmegaY.PTO.Gap.Comp.Compact

/-! The semantic contract and the physical reference move together. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function OmegaY.Keys
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f : X → X}
  {p : F K r m} {v z : Store K r m X} {M : Mode K r X}
  {d : Bool} {t l : Tag K r m X}

theorem Agree.prior (h : Agree p v z) (a : Prior w x v p) : Prior w x z p := by
  intro s i b
  rw [← h s i b]
  exact a s i b

theorem Same.physical (h : Same t l) (a : T.Physical w x t) :
    T.Physical w x l := by
  cases h with
  | atom => exact a
  | imp h | all h => exact ⟨a.1,h.prior a.2⟩

theorem Present.expand {t : Aux.Keys K X} (a : Present w x t) : Present w w.b t :=
  fun i => ⟨(a i).1,w.below _ (World.ordinal (a i).1).mem⟩

theorem Present.map {t : Aux.Keys K X} (a : Present w x t) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : Present u (f x) (f ∘ t) := by
  intro i
  obtain ⟨h,d⟩ := a i
  exact ⟨e.ord _ h (d.trans l),e.less (World.ordinal h).mem s.mem l d⟩

theorem Mode.present.map (a : M.present w x) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : (M.map f).present u (f x) := by
  cases M with
  | outer => trivial
  | localAt i t =>
    have before : Present w c t := fun j => ⟨(a.1 j).1,(a.1 j).2.trans l⟩
    exact ⟨a.1.map e s l,(e.ordered before).mpr a.2⟩

namespace Setup
theorem Physical.map (h : T.Physical w x t) (e : World.Embed T.W w c u f)
    (s : w.Site x) (l : x < c) : T.Physical u (f x) (t.map f) := by
  have lo (y) (hy : w.Site y) := e.less hy.mem s.mem l
  cases t with
  | imp | all => exact ⟨h.1.map e s l,e.prior s l h.2⟩
  | unit | empty => trivial
  | member => exact Real.live_map e h l.le lo
  | query i k a =>
    have before : Present w c k := fun j => ⟨(h.1 j).1,(h.1 j).2.trans l⟩
    refine ⟨h.1.map e s l,(e.ordered before).mpr h.2.1,
      fun j => Real.live_map e (h.2.2.1 j) l.le lo,?_⟩
    intro j
    obtain ⟨p,q⟩ := h.2.2.2 j
    exact ⟨e.ord _ p (q.trans l),lo _ (World.ordinal p) q⟩

def relabel (f : X → X) (q : Prices.Price K X) : Prices.Price K X :=
  toLex ((ofLex q).1,move f (ofLex q).2)

theorem fixed_map (e : World.Embed T.W w c u f) (j d : ℕ)
    (s : T.inWorld w (T.fixed j d)) :
    T.fixed j d = relabel f (T.fixed j d) := by
  have eq : f (T.station j d) = T.station j d := by
    have l : T.station j d < T.A.sep := T.station_below j d
    exact e.anchors _ (World.mem_low.mpr ⟨s 0 _ rfl,l.trans e.cut.high⟩) l.le
  unfold relabel fixed
  simp only [ofLex_toLex]
  congr 2
  funext i
  change (↑(T.station j d) : WithTop X) = ↑(f (T.station j d))
  rw [eq]

theorem dyn_map (e : World.Embed T.W w c u f) (i d : ℕ)
    {k : Aux.Keys K X} (a : Present w c k) :
    T.dyn u i (f ∘ k) d = relabel f (T.dyn w i k d) := by
  unfold relabel dyn
  simp only [ofLex_toLex]
  congr 2
  funext j
  simp only [move,Pi.toLex_apply,comp_apply,e.slots _ (a j).1 (a j).2,WithTop.map_coe]

theorem Physical.price (h : T.Physical w x t) (e : World.Embed T.W w c u f)
    (l : x < c) (s : T.inWorld w (T.charge w d t)) :
    T.charge u d (t.map f) = relabel f (T.charge w d t) := by
  have prior (k : Aux.Keys K X) (p : Present w x k) : Present w c k :=
    fun i => ⟨(p i).1,(p i).2.trans l⟩
  cases t with
  | unit | empty | member => exact fixed_map e _ _ s
  | query i t a => exact dyn_map e _ _ (prior _ h.1)
  | imp M | all M =>
    cases M with
    | outer => exact fixed_map e _ _ s
    | localAt => exact dyn_map e _ _ (prior _ h.1.1)

variable [WellFoundedLT X]

theorem Holds.cast (h : T.Holds w d t) (s : Same t l) : T.Holds w d l := by
  obtain ⟨x,a,b,c,e,z,m,g⟩ := h
  rw [s.charge T w d] at c e
  exact ⟨x,a,s.physical b,c,e,z,m.trans s,g⟩

theorem Holds.map (h : T.Holds w d t) (e : World.Embed T.W w w.b u f)
    (z : ∀ x, w.Site x → T.Edge (T.charge w d t) x w.b →
      T.inWorld w (T.charge w d t) → T.Edge (relabel f (T.charge w d t)) (f x) u.b) :
    T.Holds u d (t.map f) := by
  obtain ⟨x,a,b,c,h,l,m,g⟩ := h
  have lt := h.lt
  refine ⟨f x,e.sites _ a lt,b.map e a lt,?_,?_,l.map f,m.map f,g.transport a lt e⟩
  · rw [b.price e lt c]
    exact World.support_map c (fun y hy => e.points _ (by rwa [World.below_iff]))
  · rw [b.price e lt c]
    exact z _ a h c

structure Flow (T : Setup K r m D X) (w u : T.State) (f : X → X) (p : Prices.Price K X) :
    Prop extends World.Embed T.W w w.b u f where
  ends : ∀ q, q < p → ∀ x, w.Site x → T.Edge q x w.b → T.inWorld w q →
    T.Edge (relabel f q) (f x) u.b

variable {q : Prices.Price K X}

theorem Flow.transport (e : T.Flow w u f q) (h : T.Holds w d t)
    (l : T.charge w d t < q) : T.Holds u d (t.map f) :=
  h.map e.toEmbed (e.ends _ l)

theorem Flow.all (e : T.Flow w u f q) (h : T.Holds w d t)
    (l : T.Above q) : T.Holds u d (t.map f) :=
  e.transport h (l w d t)

theorem Flow.push (e : T.Flow w u f q) (l : T.Above q) :
    T.data.Push w u (ren K r m f) := by
  refine ⟨fun h => e.ready h,?_⟩
  intro v d p a h
  change T.Holds u d (label (Mode.map f .outer) (Store.map f v) p)
  rw [e.toEmbed.label (M := .outer) trivial a p]
  exact e.all h l

omit [WellFoundedLT X] in
theorem copy_flow (q : Prices.Price K X)
    (e : World.Copy T.W w u f c (ofLex q).1 (ofLex q).2) : T.Flow w u f q :=
  ⟨e.toEmbed,fun _ l _ hx h s => e.returns _ _ _ hx.mem s (Prices.earlier.mp l) h⟩

end Setup
end OmegaY.PTO.Gap.Comp.Compact

/-! Ordinary calls on a copied argument environment. All captured names
are interpreted relative to the receiving closure's own prefix. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f : X → X}
  {p q : F K r m} {v z : Store K r m X} {M : Mode K r X}
  {d : Bool} {t l : Tag K r m X}

theorem cont_lt (s : T.Physical w x t)
    (lim : ∀ M v p q, t = .imp M v p q → M = .outer ∨
      max p.shape.depth q.shape.depth + 1 ≤ D)
    (univ : ∀ M v a i p, t = .all M v a i p → M = .outer ∨ p.shape.depth + 1 ≤ D) :
    T.charge w true t < T.charge w false t := by
  have basic : T.fixed 0 (tick true) < T.fixed 0 (tick false) := T.fixed_lt _ (by decide)
  have high (n : ℕ) : 4*n+tick true < 4*n+tick false := by simp [tick]
  cases t with
  | unit | empty | member => exact basic
  | query i t a =>
    exact T.dyn_lt _ _ _ s.1.expand (high _) (by simp [Prices.width,tick])
  | imp M v p q =>
    cases M with
    | outer => exact T.fixed_lt _ (high _)
    | localAt i t =>
      have l := (lim _ _ _ _ rfl).resolve_left (by simp)
      exact T.dyn_lt _ _ _ s.1.1.expand (high _) (by simp only [Prices.width,tick, Bool.false_eq_true, if_false]; omega)
  | all M v a i p =>
    cases M with
    | outer => exact T.fixed_lt _ (high _)
    | localAt j t =>
      have l := (univ _ _ _ _ _ rfl).resolve_left (by simp)
      exact T.dyn_lt _ _ _ s.1.1.expand (high _) (by simp only [Prices.width,tick, Bool.false_eq_true, if_false]; omega)

theorem ordinary_lt (s : T.Physical w x (label .outer v p)) :
    T.charge w true (label .outer v p) < T.charge w false (label .outer v p) := by
  apply cont_lt s
  · intro M v' p' q' h
    left
    cases p with
    | imp => exact (Tag.imp.inj h).1.symm
    | all => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction
  · intro M v' a i p' h
    left
    cases p with
    | all => exact (Tag.all.inj h).1.symm
    | imp => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction

variable [WellFoundedLT X]

theorem Holds.consume (h : T.Holds w d t) :
    ∃ u f, T.Flow w u f (T.charge w d t) ∧ World.Rebase T.W w u f ∧
      T.Consume u (T.Holds u) d (t.map f) := by
  obtain ⟨x,s,_,_,e,a,m,g⟩ := h
  obtain ⟨u,f,c⟩ := World.copy T.W s e
  refine ⟨u,f,copy_flow _ c,c.toRebase,?_⟩
  have h := good_iff.mp g _ _ c.body
  have hy := m.map f
  generalize a.map f = aa at h hy
  generalize t.map f = tt at hy ⊢
  cases d with
  | false => exact fun a => h (a.cast hy.symm)
  | true =>
    cases hy with
    | atom => exact h
    | imp eq =>
      intro A B
      exact h (A.cast ((show Agree _ _ _ from fun s i a =>
        eq _ _ (.inl a)).symm.label _)) (B.cast ((show Agree _ _ _ from fun s i a =>
        eq _ _ (.inr a)).symm.label _))
    | all eq =>
      exact fun z a b => h z a (b.cast ((eq.write z).symm.label _))

theorem Holds.send (h : T.Holds w false t) (a : T.Holds w true t)
    (lt : T.charge w true t < T.charge w false t) : T.Win w := by
  obtain ⟨u,f,e,r,next⟩ := h.consume
  exact r.raise (next (e.transport a lt))

theorem Holds.finish (h : T.Holds w true .empty) : T.Win w := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  exact r.raise next

theorem Holds.external {n} (h : T.Holds w true (.member n .outside)) : n ∈ w.tickets := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  rw [r.eq]
  exact next

theorem Flow.form {price : Prices.Price K X} (e : T.Flow w u f price)
    (ok : Ready w w.b v) (a : T.Holds w d (label .outer v p))
    (lt : T.charge w d (label .outer v p) < price) :
    T.Holds u d (label .outer (Store.map f v) p) := by
  have eq := e.toEmbed.label (M := .outer) trivial ok p
  exact eq.symm ▸ e.transport a lt

theorem invoke (ok : T.data.ok w v) (a : T.data.has w d v p)
    (b : T.data.demand w d v p) : T.data.win w := by
  change Ready w w.b v at ok
  change T.Holds w d (label .outer v p) at a
  cases d with
  | false =>
    apply a.send b
    obtain ⟨_,_,s,_⟩ := a
    exact ordinary_lt s
  | true =>
    cases p with
    | atom => exact False.elim b
    | imp p q =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      have lt (d) (t : F K r m) (l : t.shape.depth ≤ max p.shape.depth q.shape.depth) :
          T.charge w d (label .outer v t) < T.charge w true (label .outer v (.imp p q)) := by
        apply (T.public_lt _ _ _ _).trans
        apply T.fixed_lt
        simp only [tick,if_true]
        omega
      exact rebase.raise (h (e.form ok b.1 (lt _ _ (le_max_left _ _)))
        (e.form ok b.2 (lt _ _ (le_max_right _ _))))
    | all s i p =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      obtain ⟨z,l,k⟩ := b
      have n := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) l
      have l' : T.charge w false (label .outer (put v s i z) p) <
          T.charge w true (label .outer v (.all s i p)) := by
        apply (T.public_lt _ _ _ _).trans
        apply T.fixed_lt
        simp [tick]; omega
      have t := e.form (ok.write l i) k l'
      rw [Store.write] at t
      exact rebase.raise (h _ n t)
end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! A law can observe comparisons, but only new blocks furnish new
ordinal names. This is the portfolio of operations used by the law
scripts, with concrete name transport. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {f : X → X} {v : Store K r m X}

abbrev Route (T : Setup K r m D X) (w u : T.State) (f : X → X) :=
  T.Flow w u f (T.ordBudget 0)

theorem routePush (a : T.Route w u f) : T.data.Push w u (ren K r m f) :=
  a.push (T.fixed_high _ _ (by omega))

theorem routeVal (a : T.Route w u f) {d p} (ok : Ready w w.b v)
    (h : T.data.has w d v p) : T.data.has u d (Store.map f v) p :=
  (routePush a).has ok h

omit [WellFoundedLT X] in
theorem routeOrder (a : T.Route w u f) (ok : Ready w w.b v) (i j) :
    ((Store.map f v).ord i < (Store.map f v).ord j ↔ v.ord i < v.ord j) ∧
    ((Store.map f v).ord i = (Store.map f v).ord j ↔ v.ord i = v.ord j) :=
  ⟨(a.cmp _ _ (ok .ord i) (ok .ord j)).1,(a.cmp _ _ (ok .ord i) (ok .ord j)).2.1⟩

structure LawOps (T : Setup K r m D X) : Prop where
  alloc : ∀ {w v n} (d) (p : F K r m), Callable d p → T.data.pay (n+1) w → T.data.ok w v →
    (∀ u f, T.Route w u f → T.data.pay n u →
      T.data.demand u d (Store.map f v) p → T.Win u) →
    (∀ u f, T.Route w u f → T.data.pay n u →
      T.data.has u d (Store.map f v) p → T.Win u) →
    T.Win w
  later : ∀ {w n}, T.data.pay (n+1) w →
    (∀ u f, T.Route w u f → T.data.pay n u → ∀ z, z ∈ u.ord →
      (∀ a ∈ w.ord, f a < z) → T.Win u) → T.Win w

end OmegaY.PTO.Gap.Comp.Compact.Setup
