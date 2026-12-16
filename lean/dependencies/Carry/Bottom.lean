import Carry.Lower

/-! Static windows need no data layer or supply layer. One positive
row is kept for the terminal marker even at pairs with no logical
edge. -/
namespace OneY.PairPTO.Window.Bottom
open Ordinal Scores
variable {H n u c t x y p : ℕ} {D : Scores} {M : Prices}

def Covers (H n : ℕ) (M : Prices) (D : Scores) :=
  ∀ {x y}, x≤y → y<n → min (min x H) (M 0 x y)+1≤D 0 x y

theorem initial (H n : ℕ) : Covers H n Prices.full Scores.initial := by
  intro a b _ _
  unfold Scores.initial Prices.full;omega

theorem move (l : Covers H n M D) (a : H≤c) (b : c<u) (d : u<n) (p : ℕ) :
    Covers H (n+(u-c)) (Prices.copy M c u 0 p)
      (Scores.copy D c u 0 (p+1)) := by
  intro x y xy hy
  unfold Scores.copy Prices.copy Score.copy Price.copy Score.seam Price.seam
  have lock (x) := Mixed.locked a u x
  simp only [Score.updated_above (Nat.le_refl _)]
  by_cases yu : y<u
  · rw [if_pos yu,if_pos yu];exact l xy (by omega)
  rw [if_neg yu,if_neg yu]
  by_cases xc : x<c
  · rw [if_pos xc,if_pos xc];exact l (by omega) (by omega)
  rw [if_neg xc,if_neg xc]
  by_cases xu : x<u
  · rw [if_pos xu,if_pos xu]
    have left := l xu.le d
    have right := l (x:=c) (y:=y-(u-c)) (by omega) (by omega)
    have z := lock (M 0 c (y-(u-c)))
    simp only [Score.cap, Prices.cap, Nat.lt_irrefl,↓reduceIte];omega
  rw [if_neg xu,if_neg xu,min_eq_right (by omega : H≤x),lock]
  have z := l (x:=x-(u-c)) (y:=y-(u-c)) (by omega) (by omega)
  rwa [min_eq_right (by omega : H≤x-(u-c))] at z

theorem reset (_v : D.Valid 1 (n+1)) (b : c<n) (d : y<c)
    (pay : 0<D 0 c n) (h : 0<D 0 y c) :
    ∃ E, Round 1 (n+1) D (n+1) E ∧
      (∀ i x y, y<n → E i x y=D i x y) ∧ 0<E 0 y n := by
  have prep := Prepare.one b (Nat.lt_succ_self _) (show 0<1 by decide)
    (show 0+1≤D 0 c n from pay)
  refine ⟨Scores.copy D c n 0 0,⟨_,_,_,prep,by omega,rfl⟩,
    fun _ _ _ hy => Score.copy_internal hy,?_⟩
  have eq := Score.copy_old (D:=D 0) (k:=0) (j:=0) (i:=0) b d.le
  rw [Price.old_of_lt d,Price.old_cut b,Score.updated_above le_rfl] at eq
  exact h.trans_eq eq.symm

def State (x : Point 0 H) (t n : ℕ) (D : Scores) :=
  x.Alive t ∧ n=(stage 0 H t).width ∧ D.Valid 1 (n+1) ∧
    Covers H n (stage 0 H t).M D ∧ 0<D 0 ((stage 0 H t).pos x.name) n

theorem beginAt (H) : State (right 0 H) 0 (H+2) Scores.initial :=
  ⟨show H+1<H+2 by omega,rfl,initial_valid _ _,initial _ _,Nat.zero_lt_succ _⟩

theorem advance {x : Point 0 H} (h : State x t n D) :
    ∃ m E e, Prepare 1 (n+1) D (m+1) E e ∧ State x (t+1) m E := by
  obtain ⟨alive,len,v,l,h⟩ := h
  have newer := alive.mono (Nat.le_succ t)
  let S := stage 0 H t
  let a := active 0 H t
  by_cases ok : S.Edge a.k a.p a.c a.u
  · have g := permitted rfl ok
    have d := S.slot ok.2.2.1.2.1
    have cu := ok.2.2.1.2.2
    have z : a.k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ok.1)
    have upper := g.2.resolve_left (Nat.not_lt_zero _)
    have cover := l cu.le (d.trans_eq len.symm)
    rw [min_eq_right g.1] at cover
    have p := ok.2.2.2
    rw [z] at p
    change S.pos a.p < H at upper
    change min H (S.M 0 (S.pos a.c) (S.pos a.u))+1 ≤ D 0 (S.pos a.c) (S.pos a.u) at cover
    have paid : S.pos a.p+1+1 ≤ D 0 (S.pos a.c) (S.pos a.u) := by omega
    have prep := (Prepare.one cu (d.trans_eq len.symm) (show 0<1 by decide) paid).appendLast
    refine ⟨_,_,_,prep,newer,?_,prep.valid v,?_,?_⟩
    · rw [stage_fire rfl ok];exact congrArg (fun m => m+(S.pos a.u-S.pos a.c)) len
    · rw [stage_fire rfl ok]
      change Covers _ _ (Prices.copy _ _ _ a.k _) _
      rw [z];exact move l g.1 cu (d.trans_eq len.symm) _
    rw [stage_fire rfl ok,S.pos_old _ ok alive]
    have b := S.slot alive
    have edge := h.trans_le (prep.ge (i:=0) (x:=S.pos x.name) (y:=n)
      (b.trans_eq len.symm).le)
    have tip := prep.last (Nat.zero_lt_succ _)
    change Price.old (S.pos a.c) (S.pos a.u) n = n+(S.pos a.u-S.pos a.c) at tip
    rwa [tip] at edge
  · refine ⟨_,_,_,.refl,newer,?_,v,?_,?_⟩ <;>
      rw [stage_succ,Source.Stage.next,dif_neg ok] <;> assumption

theorem waitUntil {x : Point 0 H} {s : ℕ} (h : State x t n D) (le : t≤s) :
    ∃ m E e, Prepare 1 (n+1) D (m+1) E e ∧ State x s m E := by
  induction le with
  | refl => exact ⟨_,_,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨m,E,e,u,k⟩ := ih
    obtain ⟨a,b,c,p,v⟩ := advance k
    exact ⟨_,_,_,u.trans p,v⟩

theorem descend {x y : Point 0 H} (s : State x t n D) (q : lt y x) :
    ∃ t m E, Round 1 (n+1) D (m+1) E ∧ State y t m E := by
  obtain ⟨v,hv⟩ := y.born
  let u := max t v
  have hy : y.Alive u := Point.Alive.mono hv (Nat.le_max_right t v)
  obtain ⟨w,E,e,p,hx,len,h,B,g⟩ := waitUntil s (Nat.le_max_left t v)
  have b := lt_at hy hx q
  have xx := ((stage 0 H u).slot b.2.1).trans_eq len.symm
  have price := B b.2.2.le xx
  obtain ⟨F,r,eq,hF⟩ := reset h xx b.2.2 g
    (lt_of_lt_of_le (Nat.zero_lt_succ _) price)
  refine ⟨u,w,F,p.before_round r,hy,len,r.valid h,?_,hF⟩
  intro x z a m
  rw [eq _ _ _ m];exact B a m

theorem marked (x : Point 0 H) (h : State x t n D) (a : Acc (R 1) (n+1,D)) :
    typein lt x ≤ a.rank := by
  induction x using (ordered 0 H).wf.induction generalizing D n t with
  | h x ih =>
    apply le_of_forall_lt
    intro o l
    obtain ⟨y,rfl⟩ := typein_surj lt (l.trans (typein_lt_type _ x))
    have j := (typein_lt_typein lt).mp l
    obtain ⟨v,w,E,u,b⟩ := descend h j
    have step : R 1 (w+1,E) (n+1,D) := u
    exact (ih y j b (a.inv step)).trans_lt (a.rank_lt_of_rel step)

theorem static (H : ℕ) : orderType 0 H ≤
    Order.succ (roundRank (s:=1) (by decide) (H+3)) := by
  have last : typein lt (right 0 H) ≤ roundRank (s:=1) (by decide) (H+3) :=
    marked _ (beginAt H) (round_accessible (by decide) _)
  apply le_of_forall_lt
  intro o h
  obtain ⟨y,rfl⟩ := typein_surj (@lt 0 H) h
  apply Order.lt_succ_iff.mpr
  rcases top y with e|e
  · rw [e];exact last
  exact ((typein_lt_typein lt).mpr e).le.trans last

theorem exact_first : ceiling 0=seedRank 2 := by
  apply (Stamp.equal_iff 0).mpr
  intro H
  exact ⟨H+4,(static H).trans (Order.succ_le_iff.mpr
    (roundRank_strict (by decide) (Nat.lt_succ_self _)))⟩

#print axioms descend
#print axioms static
#print axioms exact_first
end OneY.PairPTO.Window.Bottom
