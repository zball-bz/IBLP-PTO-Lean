/-
Adapted from Carry/OpenInduction.lean and its cited sources in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here all initial prices are
strictly earlier positions. Each component uses the same fixed width.
-/
import GapNext.JLoad

namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Geo OneY.PairPTO.ACA.Geo.Mixed
open GapStudy.GapNext.Spines
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {n m i j : ℕ}
    {K : Ledger M 1 2} {B : Board N 1} {z : N}
variable {A : Tree N} {p : N → Prop} {state : N → N} {step : N → N → Prop}

variable (D : Fibre.Graph A M state step) (hp : Ad M p)
private def Fails (A : Tree N) (p : N → Prop) (x : N) : Prop :=
  ∃ z, A.sub x z ∧ ¬ p z

private def Active (A : Tree N) (p : N → Prop) (x : N) : Prop :=
  Fails A p x ∧ ∀ z, A.lt z x → ¬ A.sub x z → p z

include D hp in
private theorem fails : Ad M (Fails A p) :=
  M.ex (p := fun x z => A.sub x z ∧ ¬ p z)
    (fun hx hz => (D.sub hx hz).and (hp.subst hz).neg)

include D hp in
private theorem active : Ad M (Active A p) :=
  (fails D hp).and (M.all (p := fun x z => A.lt z x → ¬ A.sub x z → p z)
    (fun hx hz => (D.lt hz hx).imp ((D.sub hx hz).neg.imp (hp.subst hz))))

include D hp in
private theorem begin_active {a : N} (bad : ¬ p a) : ∃ n, Active A p (A.root n) := by
  obtain ⟨k,hk⟩ := A.cover a
  obtain ⟨n,hn,low⟩ := M.least ((fails D hp).subst D.root) ⟨k,a,hk,bad⟩
  refine ⟨n,hn,fun z lt out => ?_⟩
  rcases A.roots lt with inside | ⟨m,mn,h⟩
  · exact (out inside).elim
  · exact Classical.byContradiction fun b => (not_le_of_gt mn) (low m ⟨z,h,b⟩)

include D hp in
private theorem next_active
    (prog : ∀ i, (∀ j, A.lt j i → p j) → p i) (x : N) (live : Active A p x) :
    ∃ q, A.child x q ∧ Active A p q := by
  have someChild : ∃ q, A.child x q ∧ Fails A p q := by
    by_contra h
    have ok : ∀ z, A.sub x z → z ≠ x → p z := by
      intro z b ne
      obtain ⟨q,hq,g⟩ := (A.split b).resolve_left ne
      exact Classical.byContradiction fun bad => h ⟨q,hq,z,g,bad⟩
    obtain ⟨z,sz,bad⟩ := live.1
    by_cases e : z = x
    · subst z
      exact bad (prog x fun y hy => by
        by_cases b : A.sub x y
        · have ne : y ≠ x := by
            intro eq
            subst y
            exact A.irrefl _ hy
          exact ok y b ne
        · exact live.2 y hy b)
    · exact bad (ok z sz e)
  let test := fun i => ∃ q, A.child x q ∧ Fails A p q ∧ A.digit q = i
  have htest : Ad M test := M.ex (p := fun i q => A.child x q ∧ Fails A p q ∧ A.digit q = i)
    (fun hi hq => (D.child (M.K x) hq).and
      (((fails D hp).subst hq).and ((D.digit.comp hq).eq hi)))
  obtain ⟨q,cq,bq⟩ := someChild
  obtain ⟨i,⟨w,cw,bw,eq⟩,low⟩ := M.least htest ⟨_,q,cq,bq,rfl⟩
  refine ⟨w,cw,bw,fun y yw out => ?_⟩
  by_cases b : A.sub x y
  · obtain ⟨t,ct,lt,hy⟩ := (A.siblings cw b yw).resolve_left out
    exact Classical.byContradiction fun bad =>
      (not_le_of_gt (lt.trans_eq eq)) (low _ ⟨t,ct,⟨y,hy,bad⟩,rfl⟩)
  · exact live.2 y (A.trans yw (A.before cw)) b




include D in
theorem induction (b : B.Internal M) (t : B.Rules M 1 step) (s : Steps K m)
    (a : ∀ n, StrictInit M B m (state (A.root n))) : TI M A.lt := by
  intro q dq grow i
  by_contra bad
  obtain ⟨n,y⟩ := begin_active D dq bad
  have first := load s (a n) (t.shape _ (a n).1)
  have adm : Ad M (fun l => ∀ j, Active A q j → ¬B.Live K (state j) l) :=
    M.all fun l j => ((active D dq).subst j).imp (b.live K (D.stateFn.comp j) l).neg
  refine K.ti _ adm ?_ _ (A.root n) y first
  intro l ih j act live
  obtain ⟨z,c,g⟩ := next_active D dq grow j act
  obtain ⟨v,f,L⟩ := live.round t b (D.sound c)
  exact ih _ f _ g L

#print axioms induction
end GapStudy.GapNext.SpineOrder

