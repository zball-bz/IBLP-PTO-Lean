import GapNext.DynamicFlag

/-! Any future comparison can first wait in the finite process and then move the
mark down by one proper truncation.
The argument follows OneYTruth/BareGap/Flag and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


variable {x y : Point r} {D : Scores}

theorem Flag.next (h : Flag x t D) :
    ∃ E e, Prep 1 ((stage r t).width+2) D ((stage r (t+1)).width+2) E e ∧ Flag x (t+1) E := by
  let S := stage r t
  let a := schedule t
  by_cases b : S.Edge a.k a.p a.c a.u
  · rw [stage_succ,Stage.next,dif_pos b]
    let c := S.pos a.c
    let u := S.pos a.u
    let p := S.pos a.p
    have cu : c<u := b.2.2.1.2.2
    have un : u<S.width := S.slot b.2.2.1.2.1
    have k0 : a.k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b.1)
    let E := update 1 D (c+1) (u+1) 0 (p+1)
    have charge : p+1+1 ≤ D 0 (c+1) (u+1) := by
      have f := b.2.2.2
      rw [k0] at f
      exact (Nat.succ_le_succ f).trans (h.shield _ _ cu.le un)
    have prep : Prep 1 (S.width+2) D ((S.fire a b).width+2) E (Price.old (c+1) (u+1)) := by
      rw [show (S.fire a b).width+2=S.width+2+((u+1)-(c+1)) from by
        change S.width+(u-c)+2=_
        omega]
      exact Prep.one (Nat.succ_lt_succ cu) (by omega) (by decide) charge
    have v : Shield (S.fire a b).width (S.fire a b).M E := by
      change Shield _ (Prices.copy S.M c u a.k p) _
      rw [k0]
      exact h.shield.copy cu un
    refine ⟨_,_,prep,Point.Alive.mono h.born (Nat.le_succ _),?_,?_⟩
    · rw [stage_fire (a:=a) rfl b]; exact v
    rw [stage_fire (a:=a) rfl b,S.pos_old a b h.born]
    exact link_copy un h.link
  rw [stage_succ,Stage.next,dif_neg b]
  refine ⟨D,id,.refl,Point.Alive.mono h.born (Nat.le_succ _),?_,?_⟩
  · rw [stage_succ,Stage.next,dif_neg b];exact h.shield
  rw [stage_succ,Stage.next,dif_neg b];exact h.link

theorem Flag.wait (h : Flag x t D) (l : t ≤ i) :
    ∃ E e, Prep 1 ((stage r t).width+2) D ((stage r i).width+2) E e ∧ Flag x i E := by
  induction l with
  | refl => exact ⟨D,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨_,_,e,u⟩ := ih
    obtain ⟨_,_,f,z⟩ := u.next
    exact ⟨_,_,e.trans f,z⟩

theorem Flag.descend (h : Flag x t D) (l : lt y x) :
    ∃ i E, step 1 ((stage r i).width+2,E) ((stage r t).width+2,D) ∧ Flag y i E := by
  obtain ⟨s,v⟩ := y.born
  let i := max s t
  let S := stage r i
  obtain ⟨G,_,p,w⟩ := h.wait (show t ≤ i from le_max_right ..)
  have b : y.Alive i := Point.Alive.mono v (le_max_left ..)
  let c := S.pos x.name+1
  let u := S.width+1
  have g := (lt_at b w.born l).2.2
  have r0 := S.slot w.born
  have cu : c<u := Nat.succ_lt_succ r0
  have q : Prep 1 (S.width+2) G _ _ _ := Prep.one cu (Nat.lt_succ_self _)
    (show 0<1+1 by decide) w.link
  let E := update 1 G c u 0 0
  have d : step 1 (S.width+2,E) (S.width+2,G) := ⟨_,_,_,q,by omega,rfl⟩
  refine ⟨i,E,before p d,b,?_,?_⟩
  · intro j k a t
    change _ ≤ Price.copy (G 0) c u 0 (j+1) (k+1)
    rw [Price.copy_internal (Nat.succ_lt_succ t)]
    exact w.shield _ _ a t
  have x0 : S.pos y.name+1<c := Nat.succ_lt_succ g
  change 0 < Price.copy (G 0) c u 0 (S.pos y.name+1) u
  rw [Price.copy,if_neg (Nat.lt_irrefl u),if_pos x0,show u-(u-c)=c by omega]
  exact Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_pos _) (w.shield _ _ g.le r0))

#print axioms Flag.next
#print axioms Flag.descend
end GapStudy.GapNext.Dynamic

