import Carry.Narrow

/-! The marked order comparison using the improved score bound. -/
namespace OneY.PairPTO.Window.Relax.Narrow
open Ordinal
variable {r H n m t : ℕ} {D E : Scores} {x y : Point r H}

def Mark (x : Point r H) (t n : ℕ) (D : Scores) :=
  x.Alive t ∧ n=(stage r H t).width ∧ Holds r H n (stage r H t).M D ∧
    0<D 0 ((stage r H t).pos x.name+1) (n+1)

theorem advance (h : Mark x t n D) :
    ∃ m E e, Prep r (n+2) D (m+2) E e ∧ Mark x (t+1) m E := by
  obtain ⟨alive,len,l,h⟩ := h
  have newer := alive.mono (Nat.le_succ t)
  let S := stage r H t
  let a := active r H t
  by_cases ok : S.Edge a.k a.p a.c a.u
  · have g := permitted rfl ok
    have d := (S.slot ok.2.2.1.2.1).trans_eq len.symm
    have cu := ok.2.2.1.2.2
    have p := ok.2.2.2
    have cover := l ok.1 cu.le d (Or.inr (show 0<S.M a.k (S.pos a.c) (S.pos a.u)
      from lt_of_lt_of_le (Nat.zero_lt_succ _) p))
    have paid : fee r a.k (S.pos a.p)+1 ≤ D a.k (S.pos a.c+1) (S.pos a.u+1) := by
      unfold readAt fee clip at cover
      have g' : a.k<r ∨ S.pos a.p<H := g.2
      change S.pos a.p+1≤S.M a.k (S.pos a.c) (S.pos a.u) at p
      unfold fee
      dsimp [S,a] at p g' cover ⊢
      split_ifs at * <;> omega
    have c1 : S.pos a.c+1 < S.pos a.u+1 := Nat.succ_lt_succ cu
    have q := Prep.one c1 (show S.pos a.u+1<n+2 by omega) ok.1 paid
    let m := n+(S.pos a.u-S.pos a.c)
    rw [show n+2+(S.pos a.u+1-(S.pos a.c+1))=m+2 by unfold m;omega] at q
    refine ⟨m,_,_,q,newer,?_,?_,?_⟩
    · rw [stage_fire rfl ok];exact congrArg (fun v => v+(S.pos a.u-S.pos a.c)) len
    · rw [stage_fire rfl ok]
      exact preserve l g.1 cu d ok.1
    rw [stage_fire rfl ok,S.pos_old _ ok alive]
    have bx : S.pos x.name<n := (S.slot alive).trans_eq len.symm
    have eq : Price.old (S.pos a.c+1) (S.pos a.u+1) ((stage r H t).pos x.name+1) =
        Price.old (S.pos a.c) (S.pos a.u) (S.pos x.name)+1 := by
      change Price.old _ _ (S.pos x.name+1)=_
      unfold Price.old;split_ifs <;> omega
    have pos := old_positive (r:=r) (k:=a.k) (j:=fee r a.k (S.pos a.p)) c1
      (show (stage r H t).pos x.name+1≤n+1 from Nat.succ_le_succ bx.le) h
    rw [eq,Price.old_of_ge (show S.pos a.c+1≤n+1 by omega),
      show n+1+(S.pos a.u+1-(S.pos a.c+1))=m+1 by unfold m;omega] at pos
    exact pos
  · refine ⟨_,_,_,.refl,newer,?_,?_,?_⟩ <;>
      rw [stage_succ,Source.Stage.next,dif_neg ok] <;> assumption

theorem waitUntil {s : ℕ} (h : Mark x t n D) (le : t≤s) :
    ∃ m E e, Prep r (n+2) D (m+2) E e ∧ Mark x s m E := by
  induction le with
  | refl => exact ⟨_,_,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨m,E,e,u,k⟩ := ih
    obtain ⟨a,b,c,p,v⟩ := advance k
    exact ⟨_,_,_,u.trans p,v⟩

theorem descend (r0 : 0<r) (s : Mark x t n D) (q : lt y x) :
    ∃ t m E, round r (n+2) D (m+2) E ∧ Mark y t m E := by
  obtain ⟨v,hv⟩ := y.born
  let u := max t v
  have hy : y.Alive u := Point.Alive.mono hv (Nat.le_max_right t v)
  obtain ⟨w,E,e,p,hx,len,B,g⟩ := waitUntil s (Nat.le_max_left t v)
  have b := lt_at hy hx q
  have xx := ((stage r H u).slot b.2.1).trans_eq len.symm
  have a := B (Nat.zero_lt_succ r) b.2.2.le xx (Or.inl rfl)
  unfold readAt fee clip at a
  rw [if_pos r0,if_pos r0] at a
  obtain ⟨F,l,eq,hF⟩ := reset r (Nat.succ_lt_succ b.2.2) (Nat.succ_lt_succ xx) g
    (lt_of_lt_of_le (Nat.zero_lt_succ _) a)
  refine ⟨u,w,F,before p l,hy,len,?_,hF⟩
  intro i x z hi xz m o
  rw [eq _ _ _ (Nat.succ_lt_succ m)];exact B hi xz m o

theorem marked (x : Point r H) (r0 : 0<r) (h : Mark x t n D) (a : Acc (step r) (n+2,D)) :
    typein lt x ≤ a.rank := by
  induction x using (ordered r H).wf.induction generalizing D n t with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨y,rfl⟩ := typein_surj lt (l.trans (typein_lt_type _ x))
    have j := (typein_lt_typein lt).mp l
    obtain ⟨v,w,E,u,b⟩ := descend r0 h j
    have rel : step r (w+2,E) (n+2,D) := u
    exact (ih y j b (a.inv rel)).trans_lt (a.rank_lt_of_rel rel)

#print axioms marked
end OneY.PairPTO.Window.Relax.Narrow
