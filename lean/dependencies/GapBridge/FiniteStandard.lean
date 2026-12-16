import GapBridge.FiniteAlloc
import OneYTruth.Gap.CompPlain

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompFrame, CompStandard, CompLaws.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Atomic consistency at an endpoint with no winning challenge.
Opaque predicates are interpreted by the actual positive evidence
present there. A conflicting continuation would yield a win. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OneY.PairPTO.ACA
variable {K r m D n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w : T.State} {d : Bool} {v : Store K r m X}

theorem startFinite (pay : T.data.pay 0 w) (n) : T.Pay w (T.numBudget n) :=
  Pay.lower pay (T.first_num n).le
    (fun _ a => T.fixed_fit _ _ a.high)

def frame (T : Setup K r m D X) (w : T.State) : Frame K r m ℕ (Real K r m X) X where
  eqN := Eq
  eqO := Eq
  lt := (· < ·)
  test := standard
  mem n y := T.Holds w true (.member n y)
  rel i t a := Monotone t ∧ T.Holds w true (.query i t a)

theorem compatible (e : T.data.pay 0 w) (h : ¬T.Win w) :
    ∃ B : Frame K r m ℕ (Real K r m X) X, B.eqN = Eq ∧ B.eqO = Eq ∧ B.lt = (· < ·) ∧
      B.test = standard ∧ ∀ d v a, T.data.ok w v → T.data.has w d v (.atom a) →
        Claim.Signed d (B.atom v a) := by
  refine ⟨T.frame w,rfl,rfl,rfl,rfl,?_⟩
  have bit (d) (b : Prop) (a : T.Holds w d (.bit b)) : Claim.Signed d b := by
    cases d with
    | false =>
      intro hb
      rw [Tag.bit_eq b hb] at a
      exact h (unit (startFinite e 1) a)
    | true =>
      apply Claim.pos.mpr
      by_contra hb
      rw [Tag.bit_ne b hb] at a
      exact h a.finish
  have legal (t) : (T.frame w).legal t ↔ Monotone t :=
    ⟨fun p i j l => le_of_lt_or_eq (p i j l),fun p _ _ l => (p l).lt_or_eq⟩
  intro d v a _ k
  change T.Holds w d (evalAtom .outer v a) at k
  cases a with
  | bot =>
    cases d with
    | true => exact False.elim (h (Holds.finish k))
    | false => exact id
  | numEq i j | test _ i j | same i j | below i j => exact bit _ _ k
  | legal t =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | past t u =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | mem i j =>
    cases d with
    | true => exact k
    | false => exact fun l => h (Holds.send k l (T.fixed_lt _ (show tick true < tick false by decide)))
  | call i t a =>
    rw [evalAtom] at k
    split at k
    next ok =>
      cases d with
      | true => exact ⟨ok.1,k⟩
      | false =>
        intro l
        have p : T.Holds w false (label .outer v (.atom (.call i t a))) := by
          rw [label,evalAtom,if_pos ok]
          exact k
        obtain ⟨_,_,phy,_⟩ := p
        have price := ordinary_lt phy
        rw [label,evalAtom,if_pos ok] at price
        exact h (k.send l.2 price)
    next bad =>
      cases d with
      | true => exact False.elim (h k.finish)
      | false => exact fun l => bad ⟨l.1,trivial⟩

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Instantiating the finite signed proof interpreter and numerical
instructions. An external answer is recorded only at an endpoint
strictly below the endpoint of the question. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {v : Store K r m X}

theorem rules (T : Setup K r m D X) : Rules T.data where
  lower h l := T.fixed_lower _ l h
  sub h σ := Ready.sub h σ
  read h s i := h s i
  write h a i := Ready.write h a i
  atoms pay no := by
    obtain ⟨B,_,_,_,_,a⟩ := compatible pay no
    exact ⟨B,a⟩
  invoke := invoke
  alloc d p h e ok b a := T.lawOps.alloc d p h e ok
    (fun _ _ f => b _ _ (routePush f))
    (fun _ _ f => a _ _ (routePush f))

omit [WellFoundedLT X] in
theorem readNum {a : Atom K r m} {p} (h : NumAtom v a p) :
    evalAtom .outer v a = .bit p := by
  cases h with
  | bot => exact (Tag.bit_ne False id).symm
  | eq | test => rfl

def add (T : Setup K r m D X) (w : T.State) (n : ℕ) : T.State :=
  { w with tickets := insert n w.tickets }

omit [WellFoundedLT X] in
theorem add_ren (n) : World.Embed T.W w w.b (T.add w n) id := by
  refine ⟨w.boundary,Set.subset_insert _ _,fun _ a => World.lower a,fun _ _ _ _ h => h,
    fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => h,fun _ _ _ => rfl,?_⟩
  · exact fun _ h _ => ⟨⟨h.high,h.whole⟩,h.mem⟩
  · intro j t a b _ _ _ h
    rwa [World.move_id]

theorem ask {x : ℕ} (a : x ∈ w.tickets) (e : T.data.pay (n+1) w)
    (branch : ∀ y, T.P y x → ∀ u f, T.data.Push w u f →
      f.real .outside = .outside → T.data.pay n u → y ∈ u.tickets → T.Win u) :
    T.Win w := by
  apply Answer.ask x a
  intro y l
  obtain ⟨u,f,z,s,_,_⟩ := spawn_static e (T.fixed_lt (r+2) (Nat.lt_succ_self n)) 0
  have h := s.toFlow.extend (add_ren y) rfl
  obtain ⟨b,site,edge⟩ := s.pay
  have m : T.data.pay n (T.add u y) := ⟨b,(add_ren (w:=u) y).sites _
    site (u.below _ site.mem),edge⟩
  have step := branch y l (T.add u y) _ (h.push (T.fixed_high _ _ (by omega))) rfl m
    (Set.mem_insert _ _)
  exact ⟨u.b,s.lt,by rw [s.eq]; exact step⟩

def numeric (T : Setup K r m D X) : Numeric T.data T.P where
  toRules := T.rules
  finite n w := T.Pay w (T.numBudget n)
  start := startFinite
  small i e := T.fixed_lower _ e i
  allocate d p h e ok b a := allocate d p h e (show r+1 ≤ r+1 by omega) ok
    (fun _ _ f => b _ _ (f.push (T.fixed_high _ _ (by omega))))
    (fun _ _ f => a _ _ (f.push (T.fixed_high _ _ (by omega))))
  num _ _ := trivial
  member := by
    intro w d v v' i j a b h l e
    change T.Holds w d (.member (v.num i) (v.real j)) at e
    rw [h,l] at e
    exact e
  yes := by
    intro w v a b h m _ pay l
    change T.Holds w false (evalAtom .outer v a) at l
    rw [readNum h,Tag.bit_eq b m] at l
    exact unit pay l
  no := by
    intro w v a b h m _ l
    change T.Holds w true (evalAtom .outer v a) at l
    rw [readNum h,Tag.bit_ne b m] at l
    exact l.finish
  outside := .outside
  ext _ := trivial
  fixed d p h e ok b a := T.lawOps.alloc d p h e ok
    (fun _ _ f => b _ _ (routePush f) rfl)
    (fun _ _ f => a _ _ (routePush f) rfl)
  ticket w x := x ∈ w.tickets
  save d p h e ok b a := T.lawOps.alloc d p h e ok
    (fun _ _ f => b _ _ (routePush f) rfl (fun _ h => f.tickets h))
    (fun _ _ f => a _ _ (routePush f) rfl (fun _ h => f.tickets h))
  readTicket := by
    intro w v i j _ h l
    change T.Holds w true (.member (v.num i) (v.real j)) at l
    rw [h] at l
    exact l.external
  issue := by
    intro w v i j _ h l e k
    change T.Holds w false (.member (v.num i) (v.real j)) at k
    rw [h] at k
    exact issue (startFinite e 1) l k
  ask := ask

#print axioms numeric
end OmegaY.PTO.Gap.Comp.Compact.Setup

namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OneY.PairPTO.ACA Numeric
variable {K r m D : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {v : Store K r m X}
  {d : Bool} {p q : F K r m} {N : Numeric T.data T.P}


variable (M : Numeric T.data T.P)
include M

theorem simple (q : Simple p) : T.data.supplies p := by
  refine ⟨expense p,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true (0+expense p) w := ⟨by rw [Nat.zero_add]; exact pay,loss⟩
  obtain ⟨u,f,a,j,y⟩ := l.trace ok q.1 h
  obtain ⟨B,en,eo,el,_,b⟩ := compatible (T:=T) (w:=u) j.cost j.loss
  exact Claim.neg.mp (trace_real B (fun x d => b d _ x (a.ok ok)) y) (q.2 B en eo el _)

theorem posNot (L : T.LawOps) {i j : ℕ} (pay : T.data.pay 2 w)
    (ok : T.data.ok w v) (lt : v.ord i < v.ord j)
    (h : T.data.has w true v (F.atom (.below i j)).neg) : T.Win w := by
  apply L.alloc false (.atom (.below i j)) trivial pay ok
  · intro u f a pay z
    have ha := (routePush a).ok ok
    have hx := (routePush a).has ok h
    apply L.alloc false F.bot trivial pay ha
    · intro t g b pay q
      by_contra loss
      obtain ⟨_,_,_,_,_,p⟩ := compatible (T:=T) (w:=t) pay loss
      exact Claim.pos.mp (p _ _ .bot ((routePush b).ok ha) q)
    intro t g b pay q
    have z' : T.data.has u true (Store.map f v) (.atom (.below i j)) := z
    exact M.invoke ((routePush b).ok ha) ((routePush b).has ha hx)
      ⟨(routePush b).has ha z',q⟩
  intro u f a pay z
  by_contra loss
  obtain ⟨B,_,_,el,_,p⟩ := compatible (T:=T) (w:=u) (M.lower (by decide) pay) loss
  apply Claim.neg.mp (p _ _ _ ((routePush a).ok ok) z)
  rw [Frame.atom,el]
  exact (routeOrder a ok i j).1.mpr lt

theorem larger (L : T.LawOps) (i j : ℕ) (ne : i ≠ j) :
    T.data.supplies (F.ex .ord j (.atom (.below i j))) := by
  refine ⟨5,?_⟩
  intro w v pay ok h
  by_contra loss
  have l : M.Live true 5 w := ⟨pay,loss⟩
  obtain ⟨s,ρ,a,k,y⟩ := l.notNeg ok h
  apply k.loss
  apply L.later (n := 3) k.cost
  intro u f b pay z hz lt
  have o := (routePush b).ok (a.ok ok)
  have name : T.data.name u .ord z := ⟨hz,u.below _ (World.ordinal hz).mem⟩
  have ov := M.write o name j
  have lt' : (put (Store.map f (ρ.act v)) .ord j z).ord i < (put (Store.map f (ρ.act v)) .ord j z).ord j := by
    simp [put,ne,Store.map,ren,Ren.act]
    exact lt _ ((show Ready s s.b _ from a.ok ok) .ord i).1
  apply L.alloc false (F.atom (.below i j)).neg trivial pay ov
  · intro t g c pay r
    exact posNot M L pay ((routePush c).ok ov) ((routeOrder c ov i j).1.mpr lt') r
  intro t g c pay r
  have ht := (routePush c).ok ov
  have nm := M.read ht .ord j
  rw [Store.write] at r
  exact M.invoke ((routePush c).ok o) ((routePush c).has o ((routePush b).has (a.ok ok) y))
    ⟨g z,by simpa [Store.map,get,Ren.act,put,ren] using nm,r⟩

theorem laws (L : T.LawOps) (h : Law p) : T.data.supplies p := by
  rcases law_split h with q|⟨i,j,ne,rfl⟩
  · exact simple M q
  exact larger M L i j ne

#print axioms laws
end OmegaY.PTO.Gap.Comp.Compact.Setup
