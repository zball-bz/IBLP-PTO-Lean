import GapBridge.FiniteStandard

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompLocalPrice, CompDischarge, CompShift, CompLogical, CompConnect, CompGuardAtom, CompGuardLogic, CompQuery, CompRecursion.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! A later slot in a lower tuple is cheaper than *every* slot in
the current tuple. This applies to the continuation slot as well. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}

theorem lower_key (T : Setup K r m D X) {w : T.State} (h : Present w w.b t) (k : Present w w.b a)
    (lt : toLex t < toLex a) (j b c : ℕ) : T.dyn w j t b < T.dyn w j a c := by
  obtain ⟨x,e,l⟩ := lt
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨rfl,x,?_,?_⟩
  · intro y hy
    have ne : y ≠ Fin.last K := (hy.trans_le (Fin.le_last _)).ne
    simp only [Pi.toLex_apply,if_neg ne,show t y = a y from e y hy]
  change t x < a x at l
  simp only [Pi.toLex_apply,WithTop.coe_lt_coe]
  exact (w.across _ (h _).1 _ (k _).1 l _).trans_le
    ((w.first _ (k x).1).symm.trans_le ((w.inside _ (k x).1).monotone (Fin.zero_le _)))

theorem private_lt (T : Setup K r m D X) {w : T.State} (h : Present w w.b t)
    (ok : Ready w w.b v) (bound : p.shape.depth < n) (le : n ≤ D+1) (i : Fin r) (d) :
    T.charge w d (label (.localAt i t) v p) < T.dyn w i.val t (4*n) := by
  have sm (l : Tag K r m X) (e : T.charge w d l=T.fixed 0 (tick d)) :
      T.charge w d l < T.dyn w i.val t (4*n) :=
    e.trans_lt (T.base_lt _ _ h _ _ _)
  have bit (s : Prop) : T.charge w d (Tag.bit s) < T.dyn w i.val t (4*n) := by
    unfold Tag.bit
    split <;> exact sm _ rfl
  have hd : tick d ≤ 1 := by cases d <;> decide
  cases p with
  | atom b =>
    cases b with
    | call j a e =>
      rw [label,evalAtom]
      split
      next b =>
        rcases b.2 with l | ⟨rfl,l⟩
        · exact Prod.Lex.lt_iff.mpr (.inl l)
        exact T.lower_key (ok.key a) h l _ _ _
      exact sm _ rfl
    | bot | mem => exact sm _ rfl
    | _ => exact bit _
  | imp p q | all _ _ p =>
    apply T.dyn_lt _ _ _ h
    · simp only [F.shape,Prices.Form.depth] at bound
      omega
    unfold Prices.width
    omega

theorem local_cont {x : X} (s : T.Physical w x (label M v p)) (depth : p.shape.depth ≤ D) :
    T.charge w true (label M v p) < T.charge w false (label M v p) := by
  apply cont_lt s
  · intro l v' p' q' h
    right
    cases p with
    | imp => cases h; exact depth
    | all => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction
  intro l v' a i p' h
  right
  cases p with
  | all => cases h; exact depth
  | imp => contradiction
  | atom a =>
    cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
      first | contradiction | split at h <;> contradiction

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Discharging private implications and universal quantifiers.
When the premise is a recursive call, the strict decrease is at the
first differing coordinate and does not compare the slot numbers. -/

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


def At (T : Setup K r m D X) (w : T.State) (d : Bool) (M : Mode K r X)
    (v : Store K r m X) (p : F K r m) := T.Holds w d (label M v p)

def Demand (T : Setup K r m D X) (w : T.State) (M : Mode K r X)
    (v : Store K r m X) : F K r m → Prop
  | .atom _ => False
  | .imp p q => T.At w true M v p ∧ T.At w false M v q
  | .all s i p => ∃ b, Live w w.b s b ∧ T.At w false M (put v s i b) p

def Small (_T : Setup K r m D X) (M : Mode K r X) (p : F K r m) :=
    M = .outer ∨ p.shape.depth ≤ D

theorem supply {e : Prices.Price K X} (a : T.Flow w u f e)
    (ok : Ready w w.b v) (md : M.present w w.b)
    (l : T.At w d M v p) (lt : T.charge w d (label M v p) < e) :
    T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [a.toEmbed.label md ok]
  exact a.transport l lt

theorem clash (b : T.Small M p) (y : T.At w true M v p) (x : T.At w false M v p) :
    T.Win w := by
  apply Holds.send x y
  obtain ⟨_,_,s,_⟩ := x
  rcases b with rfl|h
  · exact ordinary_lt s
  exact local_cont s h

theorem discharge (md : M.present w w.b) (ok : Ready w w.b v)
    (b : T.Small M p) (a : T.At w true M v p) (h : T.Demand w M v p) :
    T.Win w := by
  unfold At at a
  obtain ⟨u,f,e,back,j⟩ := a.consume
  apply back.raise
  have lt (d) (z : Store K r m X) (s : Ready w w.b z) (q : F K r m)
      (l : q.shape.depth < p.shape.depth) :
      T.charge w d (label M z q) < T.compound w M p.shape.depth true := by
    cases M with
    | outer =>
      apply (T.public_lt _ _ _ _).trans
      apply T.fixed_lt
      unfold tick
      simp only [if_true]
      omega
    | localAt i t =>
      exact T.private_lt md.1 s l ((b.resolve_left (by simp)).trans (Nat.le_succ _)) i _
  cases p with
  | atom => exact h.elim
  | imp p q =>
    rw [Demand] at h
    exact j (supply e ok md h.1 (lt _ _ ok p (Nat.lt_succ_of_le (le_max_left _ _))))
      (supply e ok md h.2 (lt _ _ ok q (Nat.lt_succ_of_le (le_max_right _ _))))
  | all s i p =>
    obtain ⟨x,hx,a⟩ := h
    have l := e.live le_rfl (fun _ hx lt => u.below _ (e.sites _ hx lt).mem) hx
    have g := supply e (ok.write hx _) md a (lt _ _ (ok.write hx _) p (Nat.lt_succ_self _))
    rw [Store.write] at g
    exact j _ l g

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Through an ordinary installation every previous label can be moved,
including labels that carry a hidden recursion stage. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


structure Shift (T : Setup K r m D X) (w u : T.State) (f : X → X) : Prop
    extends World.Embed T.W w w.b u f where
  move : ∀ {d t}, T.Holds w d t → T.Holds u d (t.map f)

theorem Shift.trans (h : T.Shift w u f) (e : T.Shift u z g) :
    T.Shift w z (g ∘ f) := by
  refine ⟨h.toEmbed.follow e.toEmbed,?_⟩
  intro d t a
  rw [← Tag.compose]
  exact e.move (h.move a)

theorem Shift.at' (e : T.Shift w u f) (md : M.present w w.b) (ok : Ready w w.b v)
    (a : T.At w d M v p) : T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [e.toEmbed.label md ok]
  exact e.move a

theorem Shift.mode (e : T.Shift w u f) (md : M.present w w.b) :
    (M.map f).present u u.b := by
  cases M with
  | outer => trivial
  | localAt _ t =>
    exact ⟨fun j => ⟨e.ord _ (md.1 j).1 (md.1 j).2,
      u.below _ (World.ordinal (e.ord _ (md.1 j).1 (md.1 j).2)).mem⟩,
      (e.ordered md.1).mpr md.2⟩

theorem Shift.name (e : T.Shift w u f) {s : Kind} {x}
    (a : Live w w.b s (K:=K) (r:=r) (m:=m) x) : Live u u.b s (next f s x) :=
  e.live le_rfl (fun _ hx lt => u.below _ (e.sites _ hx lt).mem) a

structure Lose (T : Setup K r m D X) (w : T.State) (n : ℕ) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

theorem Lose.lower {k : ℕ} (a : T.Lose w n) (l : k ≤ n) : T.Lose w k :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem Lose.step (l : T.Lose w (n+1)) (ok : Ready w w.b v)
    (md : M.present w w.b) (d) (p : F K r m) (call : Callable d p) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u d (M.map f) (Store.map f v) p ∨
        (if d then T.Demand u (M.map f) (Store.map f v) p
         else T.At u true (M.map f) (Store.map f v) p)) := by
  by_contra no
  apply l.loss
  have hi : r+1 ≤ r+2 := by omega
  apply create (n:=n) (j:=r+2) l.pay hi d (label M v p)
    (fun _ _ _ a => a.ready ok md p)
  · intro u f h pay
    rw [← h.toEmbed.label md ok]
    have a : T.Shift w u f := ⟨h.toEmbed,fun v => h.all v (T.fixed_high _ _ hi)⟩
    cases d
    · intro t
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr t⟩
    cases p with
    | atom => exact False.elim call
    | imp =>
      intro x y
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y⟩⟩
    | all =>
      intro x y z
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y,z⟩⟩
  intro u f h pay t
  rw [← h.toEmbed.label md ok] at t
  by_contra loss
  exact no ⟨u,f,⟨h.toEmbed,fun v => h.all v (T.fixed_high _ _ hi)⟩,⟨pay,loss⟩,.inl t⟩
end OmegaY.PTO.Gap.Comp.Compact.Setup

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

variable {s : Kind} {x : ℕ}

omit [WellFoundedLT X] in
theorem Small.shift (h : T.Small M p) : T.Small (M.map f) p := by
  rcases h with rfl|z
  · exact .inl rfl
  exact .inr z

theorem Lose.posImp (l : T.Lose w (n+2)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (p.imp q)) (h : T.At w true M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false (M.map f) (Store.map f v) p ∨
       T.At u true (M.map f) (Store.map f v) q) := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md false p trivial
  · exact ⟨u,f,a,j.lower (Nat.le_succ _),.inl y⟩
  have o := a.ready ok
  have m' := a.mode md
  obtain ⟨z,g,c,k,t|t⟩ := j.step o m' false q trivial
  · have y' : T.At u true (M.map f) (Store.map f v) p := y
    exact (k.loss (discharge (c.mode m') (c.ready o) b.shift.shift
      (c.at' m' o (a.at' md ok h)) ⟨c.at' m' o y',t⟩)).elim
  rw [Store.compose,show (M.map f).map g = M.map (g ∘ f) by cases M <;> rfl] at t
  exact ⟨z,_,a.trans c,k,.inr t⟩

theorem Lose.negImp (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (p.imp q)) (h : T.At w false M v (p.imp q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f v) p ∧
      T.At u false (M.map f) (Store.map f v) q := by
  obtain ⟨u,f,a,j,y|y⟩ := l.step ok md true (p.imp q) trivial
  · exact (j.loss (clash b.shift y (a.at' md ok h))).elim
  exact ⟨_,_,a,j,y⟩

theorem Lose.posAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (.all s x p)) (h : T.At w true M v (.all s x p))
    {y} (hy : Live w w.b s (K:=K) (r:=r) (m:=m) y) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true (M.map f) (Store.map f (put v s x y)) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step (ok.write hy x) md false p trivial
  · rw [Store.write] at t
    exact (j.loss (discharge (a.mode md) (a.ready ok) b.shift
      (a.at' md ok h) ⟨_,a.name hy,t⟩)).elim
  exact ⟨_,_,a,j,t⟩

theorem Lose.negAll (l : T.Lose w (n+1)) (ok : Ready w w.b v) (md : M.present w w.b)
    (b : T.Small M (.all s x p)) (h : T.At w false M v (.all s x p)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧ ∃ y, Live u u.b s (K:=K) (r:=r) (m:=m) y ∧
      T.At u false (M.map f) (put (Store.map f v) s x y) p := by
  obtain ⟨u,f,a,j,t|t⟩ := l.step ok md true (.all s x p) trivial
  · exact (j.loss (clash b.shift t (a.at' md ok h))).elim
  exact ⟨_,_,a,j,t⟩

end OmegaY.PTO.Gap.Comp.Compact.Setup

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

theorem Lose.posPair (l : T.Lose w (n+4)) (ok : Ready w w.b v)
    (h : T.At w true .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      T.At u true .outer (Store.map f v) p ∧ T.At u true .outer (Store.map f v) q := by
  obtain ⟨u,f,a,j,h1|bot⟩ := l.posImp (M:=.outer) ok trivial (.inl rfl) h
  · obtain ⟨_,_,c,k,hp,hq⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h1
    obtain ⟨_,_,e,y,q',_⟩ := k.negImp (M:=.outer) (c.ready (a.ready ok)) trivial (.inl rfl) hq
    refine ⟨_,_,(a.trans c).trans e,y,?_⟩
    rw [← Store.compose,← Store.compose]
    exact ⟨e.at' (M:=.outer) trivial (c.ready (a.ready ok)) hp,q'⟩
  exact (j.loss (Holds.finish bot)).elim

theorem Lose.negPair (l : T.Lose w (n+5)) (ok : Ready w w.b v)
    (h : T.At w false .outer v (p.both q)) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u false .outer (Store.map f v) p ∨ T.At u false .outer (Store.map f v) q) := by
  obtain ⟨u,f,a,j,h1,_⟩ := l.negImp (M:=.outer) ok trivial (.inl rfl) h
  obtain ⟨_,_,c,k,hp|hq⟩ := j.posImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h1
  · refine ⟨_,_,a.trans c,k.lower (Nat.le_add_right _ _),.inl ?_⟩
    rw [← Store.compose]
    exact hp
  obtain ⟨_,_,e,y,q'|bot⟩ := k.posImp (M:=.outer) (c.ready (a.ready ok)) trivial (.inl rfl) hq
  · refine ⟨_,_,(a.trans c).trans e,y,.inr ?_⟩
    rw [← Store.compose,← Store.compose]
    exact q'
  exact (y.loss (Holds.finish bot)).elim

theorem Lose.bit {b : Prop} (l : T.Lose w n) (h : T.Holds w d (Tag.bit b)) :
    Claim.Signed d b := by
  cases d
  · intro e
    rw [Tag.bit_eq b e] at h
    exact l.loss (unit (startFinite (l.lower (Nat.zero_le _)).pay 1) h)
  apply Claim.pos.mpr
  by_contra e
  rw [Tag.bit_ne b e] at h
  exact l.loss h.finish

theorem Lose.legal {a : Keys K ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.legal a))) : Claim.Signed d (Monotone (v.ord ∘ a)) :=
  l.bit h

theorem Lose.past {a b : Keys K ℕ} (l : T.Lose w n)
    (h : T.At w d .outer v (.atom (.past a b))) :
    Claim.Signed d (Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (v.ord ∘ b)) :=
  l.bit h

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Public history tests and private constant lookup agree on every
atom, including a use of the current symbol at an illegal key. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]

def hereKey (v : Store K r m X) : Keys K X := v.ord ∘ keys K

def localMode (i : Fin r) (v : Store K r m X) : Mode K r X :=
  .localAt i (hereKey v)

def Tests (T : Setup K r m D X) (i : Fin r) (p : F K r m) (n : ℕ) : Prop :=
  ∀ {w v d}, T.Lose w n → Ready w w.b v → Monotone (hereKey v) →
    T.At w d (localMode i v) v p →
    T.At w (!d) .outer v (p.guarded i (keys K)) → False


theorem Lose.atomic (l : T.Lose w n) {a : Atom K r m}
    (h : evalAtom M v a = evalAtom .outer v a)
    (x : T.At w d M v (.atom a)) (y : T.At w (!d) .outer v (.atom a)) : False := by
  have z : T.At w d .outer v (.atom a) := by
    unfold At at x ⊢
    rwa [label,h] at x
  apply l.loss
  cases d
  · exact clash (.inl rfl) y z
  exact clash (.inl rfl) z y

def Allowed (v : Store K r m X) (a : Keys K ℕ) :=
    Monotone (v.ord ∘ a) ∧ toLex (v.ord ∘ a) < toLex (hereKey v)

omit [WellFoundedLT X] in
theorem callAllowed (a : Keys K ℕ) :
    (localMode i v).ok i (v.ord ∘ a) ↔ Allowed v a := by
  simp [Mode.ok,Allowed,localMode]

omit [WellFoundedLT X] in
theorem sameCall {a : Keys K ℕ} (b : Vars m) (h : Allowed v a) :
    evalAtom (localMode i v) v (.call i a b) = evalAtom .outer v (.call i a b) := by
  rw [evalAtom,evalAtom,if_pos ((callAllowed a).mpr h),if_pos ⟨h.1,trivial⟩]

theorem Lose.self (l : T.Lose w n) {a : Keys K ℕ} {b : Vars m}
    (x : T.At w true (localMode i v) v (.atom (.call i a b))) : Allowed v a := by
  by_contra e
  unfold At at x
  rw [label,evalAtom,if_neg (mt (callAllowed a).mp e)] at x
  exact l.loss x.finish

theorem same_symbol (i : Fin r) (a : Keys K ℕ) (b : Vars m) :
    T.Tests i (.atom (.call i a b)) 5 := by
  intro w v d l ok mono x y
  rw [F.guarded,if_pos rfl] at y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  cases d
  · obtain ⟨u,f,e,k,h,j⟩ := (l.lower (show 4 ≤ 5 by decide)).posPair ok y
    have hx : T.At u false (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
    exact k.atomic (sameCall b (Claim.pos.mp (k.past h))) hx j
  obtain ⟨u,f,e,k,h|j⟩ := l.negPair ok y
  · have hx : T.At u true (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
    exact Claim.neg.mp (k.past h) (k.self hx)
  have hx : T.At u true (localMode i (Store.map f v)) (Store.map f v) _ := e.at' md ok x
  exact k.atomic (sameCall b (k.self hx)) hx j

theorem atom_tests (i : Fin r) (a : Atom K r m)
    (e : Continuations.earlierSymbols i (F.atom a).shape) :
    T.Tests i (.atom a) 5 := by
  cases a with
  | call j a b =>
    rcases (show j ≤ i from e).lt_or_eq with lt|rfl
    · intro w v d l _ _ x y
      rw [F.guarded,if_neg lt.ne] at y
      exact l.atomic (by simp [evalAtom,localMode,Mode.ok,lt]) x y
    exact same_symbol _ _ _
  | _ =>
    intro w v d l _ _ x y
    exact l.atomic rfl x y

#print axioms atom_tests
end OmegaY.PTO.Gap.Comp.Compact.Setup

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


theorem Shift.here (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) : Monotone (hereKey (Store.map f v)) :=
  (e.ordered (ok.key (keys K))).mpr mono

theorem Shift.out (e : T.Shift w u f) (ok : Ready w w.b v)
    (h : T.At w d .outer v p) : T.At u d .outer (Store.map f v) p :=
  e.at' (M:=.outer) trivial ok h

theorem Shift.insideAt (e : T.Shift w u f) (ok : Ready w w.b v)
    (mono : Monotone (hereKey v)) (h : T.At w d (localMode i v) v p) :
    T.At u d (localMode i (Store.map f v)) (Store.map f v) p :=
  e.at' (M:=localMode i v) ⟨ok.key _,mono⟩ ok h

theorem Tests.imp {k : ℕ} (a : T.Tests i p n) (b : T.Tests i q k)
    (bd : (p.imp q).shape.depth ≤ D) : T.Tests i (p.imp q) (max n k + 3) := by
  intro w v d l ok mono x y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp ok md (.inr bd) x
    have o := h.ready ok
    have m' := h.here ok mono
    obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp (M:=.outer) o trivial (.inl rfl) (h.out ok y)
    · exact a (d:=true) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m')
        (s.insideAt o m' hp) zp
    exact b (d:=false) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m')
      (s.insideAt o m' hq) zq
  obtain ⟨u,f,h,j,hp,hq⟩ := l.negImp (M:=.outer) ok trivial (.inl rfl) y
  have o := h.ready ok
  have m' := h.here ok mono
  obtain ⟨z,g,s,t,zp|zq⟩ := j.posImp o (h.mode md) (.inr bd) (h.insideAt ok mono x)
  · exact a (d:=false) (t.lower (le_max_left _ _)) (s.ready o) (s.here o m') zp (s.out o hp)
  exact b (d:=true) (t.lower (le_max_right _ _)) (s.ready o) (s.here o m') zq (s.out o hq)

omit [LinearOrder X] [WellFoundedLT X] in
theorem here_write {s : Kind} {x : ℕ} (e : s = .ord → K < x)
    (v : Store K r m X) (y : Arg (Real K r m X) X s) :
    hereKey (put v s x y) = hereKey v := by
  cases s with
  | ord =>
    funext i
    change update v.ord x y i.val = v.ord i.val
    exact update_of_ne (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (e rfl)).ne _ _
  | _ => rfl

theorem Tests.all {s : Kind} {x : ℕ} (a : T.Tests i p n)
    (bd : (F.all s x p).shape.depth ≤ D) (e : s = .ord → K < x) :
    T.Tests i (.all s x p) (n+2) := by
  intro w v d l ok mono h y
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  rw [F.guarded] at y
  cases d
  · obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll ok md (.inr bd) h
    have o := b.ready ok
    obtain ⟨z,g,c,k,py⟩ := j.posAll (M:=.outer) o trivial (.inl rfl) (b.out ok y) t'
    have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
      (here_write e (Store.map f v) t).symm ▸ b.here ok mono
    have m' : (localMode i (put (Store.map f v) s x t)) = (localMode i v).map f :=
      congrArg (Mode.localAt i) (here_write e (Store.map f v) t)
    rw [← m'] at hp
    exact a (d:=false) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon)
      (c.insideAt (o.write t' x) mon hp) py
  obtain ⟨u,f,b,j,t,t',hp⟩ := l.negAll (M:=.outer) ok trivial (.inl rfl) y
  have o := b.ready ok
  obtain ⟨z,g,c,k,py⟩ := j.posAll o (b.mode md) (.inr bd) (b.insideAt ok mono h) t'
  have mon : Monotone (hereKey (put (Store.map f v) s x t)) :=
    (here_write e (Store.map f v) t).symm ▸ b.here ok mono
  refine a (d:=true) k (c.ready (o.write t' x)) (c.here (o.write t' x) mon) ?_
    (c.out (o.write t' x) hp)
  have m' : localMode i (Store.map g (put (Store.map f v) s x t)) =
      ((localMode i v).map f).map g :=
    congrArg (fun r => Mode.localAt i (g ∘ r)) (here_write e (Store.map f v) t)
  rwa [m']

end OmegaY.PTO.Gap.Comp.Compact.Setup

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


theorem convert (T : Setup K r m D X) (i : Fin r) (p : F K r m)
    (h : Continuations.earlierSymbols i p.shape) (bd : p.shape.depth ≤ D)
    (e : p.clean) : ∃ n, T.Tests i p n := by
  induction p with
  | atom a => exact ⟨_,atom_tests _ _ h⟩
  | imp p q a b =>
    simp only [F.shape,Prices.Form.depth] at bd
    obtain ⟨_,s⟩ := a h.1 (by omega) e.1
    obtain ⟨_,t⟩ := b h.2 (by omega) e.2
    exact ⟨_,s.imp t bd⟩
  | all s x p a =>
    obtain ⟨_,j⟩ := a h (Nat.le_of_succ_le bd) e.2
    exact ⟨_,j.all bd e.1⟩

def readArgs (v : Store K r m X) := v.arg (params K m)
def claim (i : Fin r) : F K r m := .atom (.call i (keys K) (params K m))

omit [WellFoundedLT X] in
theorem body_agree (T : Setup K r m D X) (i : Fin r) (v : Store K r m X) :
    Agree (T.sig.body i) v (Input.opened (hereKey v) (readArgs v)) := by
  intro s x hx
  have z := T.sig.closed i s x hx
  cases s with
  | num | set =>
    change x < m at z
    simp [get,Input.opened,z,readArgs,Val.arg,params]
  | ord =>
    change x < K+1+m at z
    by_cases e : x < K+1
    · simp [get,Input.opened,Nat.le_of_lt_succ e,hereKey,keys]
    have l : x-(K+1) < m := by omega
    simp [get,Input.opened,show ¬x ≤ K by omega,l,readArgs,Val.arg,params,Nat.add_sub_of_le (Nat.le_of_not_gt e)]

omit [WellFoundedLT X] in
theorem unfoldAt (mono : Monotone (hereKey v)) :
    label .outer v (claim (K:=K) (m:=m) i) = Tag.query i (hereKey v) (readArgs v) := by
  rw [claim,label,evalAtom,if_pos ⟨mono,trivial⟩]
  rfl

theorem Lose.mono (l : T.Lose w n) (h : T.At w true .outer v (claim i)) :
    Monotone (hereKey v) := by
  by_contra bad
  unfold At at h
  rw [claim,label,evalAtom,if_neg (fun e => bad e.1)] at h
  exact l.loss h.finish
theorem open_call (ok : Ready w w.b v) (mono : Monotone (hereKey v))
    (h : T.At w true .outer v (claim i))
    (a : T.At w false (localMode i v) v (T.sig.body i)) : T.Win w := by
  unfold At at h
  rw [unfoldAt mono] at h
  obtain ⟨u,f,e,back,c⟩ := h.consume
  apply back.raise
  have l := T.private_lt (p:=T.sig.body i) (t:=hereKey v)
    (ok.key (keys K)) ok (Nat.lt_succ_of_le (T.depth i)) le_rfl i false
  have md : (localMode i v).present w w.b := ⟨ok.key _,mono⟩
  have b := supply e ok md a l
  exact c (Holds.cast b ((T.body_agree i (Store.map f v)).label _))

theorem pack_call (ok : Ready w w.b v) (mono : Monotone (hereKey v))
    (l : T.Lose w (n+1)) (h : T.At w false .outer v (claim i))
    (a : T.At w true (localMode i v) v (T.sig.body i)) : False := by
  apply l.loss
  have hi : r+1 ≤ r+2 := by omega
  apply create (n:=n) (j:=r+2) l.pay hi true (label .outer v (claim i))
    (fun _ _ _ b => b.ready (M:=.outer) ok trivial _)
  · intro u f e _
    have s : T.Shift w u f := ⟨e.toEmbed,fun z => e.all z (T.fixed_high _ _ hi)⟩
    rw [unfoldAt mono]
    intro y
    exact clash (.inr (T.depth i)) (s.insideAt ok mono a)
      (Holds.cast y ((T.body_agree i (Store.map f v)).symm.label _))
  intro u f e _ y
  have s : T.Shift w u f := ⟨e.toEmbed,fun z => e.all z (T.fixed_high _ _ hi)⟩
  rw [← e.toEmbed.label (M:=.outer) trivial ok] at y
  exact clash (.inl rfl) y (s.out ok h)

#print axioms convert
#print axioms pack_call
#print axioms open_call
end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Public recursion equations. A single case split at the private
body gives the value or its continuation. The value is wrapped at the
price of the predicate. Opening a call uses a strictly cheaper body. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


def publicBody (i : Fin r) (p : F K r m) :=
  (F.atom (.legal (keys K))).both (p.guarded i (keys K))

theorem wrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v)
    (h : T.At w true .outer v (publicBody i (T.sig.body i)))
    (c : T.At w false .outer v (claim i)) : False := by
  obtain ⟨u,f,a,j,hk,hp⟩ := l.posPair ok h
  have o := a.ready ok
  have mono : Monotone (hereKey (Store.map f v)) := Claim.pos.mp (j.legal hk)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md false (T.sig.body i) trivial
  · exact test (d:=false) (k.lower (Nat.le_succ _)) (b.ready o) (b.here o mono)
      x (b.out o hp)
  exact pack_call (b.ready o) (b.here o mono) k (b.out o (a.out ok c)) x

theorem unwrap (test : T.Tests i (T.sig.body i) n)
    (l : T.Lose w (n+6)) (ok : Ready w w.b v)
    (c : T.At w true .outer v (claim i))
    (h : T.At w false .outer v (publicBody i (T.sig.body i))) : False := by
  obtain ⟨u,f,a,j,hk|hp⟩ := l.negPair ok h
  · exact Claim.neg.mp (j.legal hk) (j.mono (a.out ok c))
  have o := a.ready ok
  have mono := j.mono (a.out ok c)
  have md : (localMode i (Store.map f v)).present u u.b := ⟨o.key _,mono⟩
  obtain ⟨z,g,b,k,x|x⟩ := j.step o md false (T.sig.body i) trivial
  · exact k.loss (open_call (b.ready o) (b.here o mono) (b.out o (a.out ok c)) x)
  exact test (d:=true) k (b.ready o) (b.here o mono) x (b.out o hp)

theorem recursion (T : Setup K r m D X) (i : Fin r) :
    T.data.supplies (F.recursion i (T.sig.body i)) := by
  obtain ⟨n,test⟩ := T.convert i _ (T.sig.earlier i) (T.depth i) (T.sig.clean i)
  let p := claim (m:=m) (K:=K) i
  let q := publicBody i (T.sig.body i)
  refine ⟨n+12,?_⟩
  intro w v pay ok z
  by_contra loss
  have l : T.Lose w (n+12) := ⟨pay,loss⟩
  obtain ⟨_,_,a,j,h|h⟩ := l.negPair (p:=p.imp q) (q:=q.imp p) ok z
  · obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h
    exact unwrap test k (b.ready (a.ready ok)) x y
  obtain ⟨_,_,b,k,x,y⟩ := j.negImp (M:=.outer) (a.ready ok) trivial (.inl rfl) h
  exact wrap test k (b.ready (a.ready ok)) x y

#print axioms recursion
end OmegaY.PTO.Gap.Comp.Compact.Setup
