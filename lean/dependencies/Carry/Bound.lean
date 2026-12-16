import Carry.Fair
import GapBridge.NoOrdinalInduction

/-!
The mixed layout from GapBridge.MixedLedger yields a bound independent
of the finite window size. Adapts the marked-round argument of
OneY.PairPTO.Replay and OneYTruth.PairPTO.Rank from the pinned
Phyrion1343/WO-PTO-Lean (Apache-2.0).
-/
namespace OneY.PairPTO.Window
open Components Scores Migration Ordinal
variable {r H t z : Nat} {x y : Point r H} {D : Scores}

def Mark (x : Point r H) (t z : Nat) (D : Scores) : Prop :=
  x.Alive t ∧ D.Valid (r+2) (z+1) ∧ ∃ C T,
    Layout r (stage r H t).width z (stage r H t).M D C T
      (live (stage r H t).width (stage r H t).M) ∧
    Mixed.Ledger r H (stage r H t).width (stage r H t).M D C ∧
    Score.Full (D 0) (z+1) (C ((stage r H t).pos x.name)) z

theorem first (r H : Nat) : Mark (right r H) 0 (3*(H+2)) Scores.initial := by
  refine ⟨show H+1 < H+2 by omega, initial_valid _ _,_,_,Layout.initial r (H+2),
    Mixed.Ledger.initial r H (H+2),?_,Nat.lt_succ_self _,rfl⟩
  change 3*(H+1) ≤ 3*(H+2)
  omega

theorem advance (h : Mark x t z D) :
    ∃ w E e, Prepare (r+2) (z+1) D (w+1) E e ∧ Mark x (t+1) w E := by
  obtain ⟨alive,v,C,T,L,B,f⟩ := h
  have newer := alive.mono (Nat.le_succ t)
  let S := stage r H t
  let a := active r H t
  by_cases ok : S.Edge a.k a.p a.c a.u
  · have gate := permitted rfl ok
    obtain ⟨w,E,e,K,U,p,J,V,old⟩ := Mixed.fire B L S.valid (v.trim (Nat.le_succ _))
      ok.2.2.1.2.2 (S.slot ok.2.2.1.2.1) gate.1 ok.1 gate.2 ok.2.2.2
    refine ⟨w,E,e,p.appendLast,newer,p.appendLast.valid v,K,U,?_⟩
    rw [stage_fire rfl ok]
    refine ⟨J,V,?_⟩
    rw [S.pos_old a ok alive, old _ (S.slot alive)]
    have g := p.appendLast.full f
    have hl : e z = w := p.appendLast.last (Nat.zero_lt_succ z)
    rwa [hl] at g
  · refine ⟨z,D,id,.refl,newer,v,C,T,?_⟩
    rw [stage_succ,Source.Stage.next,dif_neg ok]
    exact ⟨L,B,f⟩

theorem waitUntil {u : Nat} (h : Mark x t z D) (le : t ≤ u) :
    ∃ w E e, Prepare (r+2) (z+1) D (w+1) E e ∧ Mark x u w E := by
  induction le with
  | refl => exact ⟨z,D,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨w,E,e,p,cur⟩ := ih
    obtain ⟨v,F,f,q,nxt⟩ := advance cur
    exact ⟨v,F,f ∘ e,p.trans q,nxt⟩

theorem descend (h : Mark x t z D) (l : lt y x) :
    ∃ u w F, Round (r+2) (z+1) D (w+1) F ∧ Mark y u w F := by
  obtain ⟨v,hv⟩ := y.born
  let u := max t v
  have hy : y.Alive u := Point.Alive.mono hv (Nat.le_max_right t v)
  obtain ⟨w,E,e,p,hx,vE,C,T,L,B,g⟩ := waitUntil h (Nat.le_max_left t v)
  have b := lt_at hy hx l
  let S := stage r H u
  have xx := S.slot b.2.1
  have yy := S.slot b.1
  have inc := L.inc b.2.2 xx
  have link := (L.semantic xx).rail yy inc.le
  have supply : Score.Full (E 0) (w+1) (C (S.pos y.name)) (C (S.pos x.name)) :=
    ⟨inc.le,Nat.lt_succ_of_lt link.valid,link.score⟩
  obtain ⟨F,q,eq,rail⟩ := vE.reset (by omega) (L.semantic xx).bound inc supply g
  have vF := q.valid vE
  exact ⟨u,w,F,p.before_round q,hy,vF,C,T,
    L.frame (Mixed.trim S.valid) (vF.trim (Nat.le_succ _)) eq,B.frame L eq,rail⟩

theorem accessible (h : Mark x t z D) (a : Acc (R (r+2)) (z+1,D)) : Acc lt x := by
  suffices main : ∀ b, Acc (R (r+2)) b → ∀ {x : Point r H} {t z D},
      b = (z+1,D) → Mark x t z D → Acc lt x from main _ a rfl h
  intro b p
  induction p with
  | intro b _ ih =>
    rintro i t z D rfl m
    constructor
    intro j l
    obtain ⟨u,w,F,step,g⟩ := descend m l
    exact ih _ (show R (r+2) (w+1,F) (z+1,D) from step) rfl g

instance ordered (r H : Nat) : IsWellOrder (Point r H) lt where
  wf := by
    have a := accessible (first r H) (round_accessible (by omega) _)
    constructor
    intro x
    rcases top x with e|l
    · exact e.symm ▸ a
    exact a.inv l
  trichotomous x y a b := by
    rcases lt_total x y with h | h | h
    · exact (a h).elim
    · exact h
    exact (b h).elim

theorem marked (x : Point r H) (h : Mark x t z D) (a : Acc (R (r+2)) (z+1,D)) :
    typein lt x ≤ a.rank := by
  induction x using (ordered r H).wf.induction generalizing D z t with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨y,rfl⟩ := typein_surj lt (l.trans (typein_lt_type _ x))
    have j := (typein_lt_typein lt).mp l
    obtain ⟨v,n,E,u,b⟩ := descend h j
    have step : R (r+2) (n+1,E) (z+1,D) := u
    exact (ih y j b (a.inv step)).trans_lt (a.rank_lt_of_rel step)

noncomputable def orderType (r H : Nat) := Ordinal.type (@lt r H)

theorem bound (r H : Nat) : orderType r H ≤
    Order.succ (roundRank (s:=r+2) (by omega) (3*(H+2)+1)) := by
  have last : typein lt (right r H) ≤ roundRank (s:=r+2) (by omega) (3*(H+2)+1) :=
    marked _ (first r H) (round_accessible (by omega) _)
  apply le_of_forall_lt
  intro o h
  obtain ⟨y,rfl⟩ := typein_surj (@lt r H) h
  apply Order.lt_succ_iff.mpr
  rcases top y with e|e
  · rw [e];exact last
  exact ((typein_lt_typein lt).mpr e).le.trans last

theorem below (r H : Nat) : orderType r H < seedRank (r+3) := by
  have p : 0 < r+2 := by omega
  exact (bound r H).trans_lt ((Order.succ_le_iff.mpr
    (roundRank_strict p (Nat.lt_succ_self (3*(H+2)+1)))).trans_lt (roundRank_lt p _))

#print axioms descend
#print axioms below
end OneY.PairPTO.Window
