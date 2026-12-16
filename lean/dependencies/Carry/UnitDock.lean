import Carry.UnitPower

/-! Opening the mixed simulation beneath one specified power word. -/
namespace OneY.PairPTO.Native.Mixed
open Numeric Window.Relax
variable {r n H x y i L : ℕ}

theorem data (hi : i<r) (xy : x≤y) (l : y<(slice r H L).values.length) :
    scores (word (slice r H L)) i x y=x+1 := by rw [table hi.le xy l,Cap.seed,if_pos hi]

theorem basePath (hr : 0<r) (xy : x<y) (l : y<(slice r H L).values.length) :
    (word (slice r H L)).row.forest.Ancestor x y := by
  have h : 0<scores (word (slice r H L)) 0 x y := by rw [data hr xy.le l];omega
  exact (score_iff _ xy.ne).mp h

theorem following (hr : 0<r) (l : x+1<(slice r H L).values.length) :
    (word (slice r H L)).row.forest.parent (x+1)=some x := by
  cases basePath hr (Nat.lt_succ_self _) l with
  | direct p => exact p
  | step a b =>
    have := a.lt
    have := (word (slice r H L)).row.forest.parent_left b
    omega

theorem baseHeight {a : RootedRow} (h : scores a 0 x x=x+1) : Numeric.height a.row x=x := by
  rw [scores,score_diag] at h
  exact Nat.succ.inj h

theorem high (hr : 0<r) (l : x<(slice r H L).values.length) :
    Numeric.height (word (slice r H L)).row x=x := by
  exact baseHeight (data hr le_rfl l)

theorem enter (hr : 0<r) (H n : ℕ) :
    ∃ t, StrictDescent t (power (r+1) (H+1)) ∧
      Dock r n (Cap.seed r H) (fun x => 2+2*x) t := by
  let L := 2+2*(n+1)
  let v := slice r H L
  let f := fun x => 2+2*x
  have len : v.values.length=H+1+L := size r H L
  have bound : ∀ {x}, x<n+1 → f x+1<v.values.length-1 := by
    intro x h;unfold f;unfold L at len;omega
  have live : Live r 2 (n+1) (Cap.seed r H) f v := by
    refine ⟨⟨?_,?_,?_⟩,bound,?_,?_,?_,?_⟩
    · intros;unfold f;omega
    · intro i x hi hx
      have b := bound hx
      rw [data (H:=H) (L:=L) hi le_rfl (by omega : f x<v.values.length),Cap.seed,if_pos hi]
      unfold f;omega
    · intro i x y hi xy hy
      have b := bound hy
      rw [data (H:=H) (L:=L) hi (by unfold f;omega : f x≤f y) (by omega : f y<v.values.length),
        Cap.seed,if_pos hi]
      intro j;unfold f;omega
    · intro x hx;exact following (H:=H) (L:=L) hr (by have := bound hx;omega : f x+1<v.values.length)
    · intro x hx
      rw [high (H:=H) (L:=L) hr (by have := bound hx;omega : f x+1<v.values.length)]
      unfold f;omega
    · intro x hx;exact basePath (H:=H) (L:=L) hr (bound hx) (by omega : v.values.length-1<v.values.length)
    · intros;unfold f;omega
  have up : Upper r (n+1) (Cap.seed r H) (scores (word v)) f := by
    intro x y xy yn
    have b := bound yn
    rw [table (r:=r) (H:=H) (L:=L) le_rfl (by unfold f;omega : f x≤f y) (by omega : f y<v.values.length)]
    unfold Cap.seed f;split_ifs <;> omega
  obtain ⟨t,path,q,a⟩ := trim live up (Nat.lt_succ_self n)
  have first : Step v (power (r+1) (H+1)) := step_iff_nonempty.mpr ⟨by
    intro e
    have b := power_length (r+1) (H+1)
    rw [e,List.length_nil] at b;omega,L,rfl⟩
  refine ⟨t,?_,a,q⟩
  rcases path.eq_or_strictDescent with rfl|lt
  · exact .single first
  exact Relation.TransGen.trans lt (.single first)

#print axioms enter
end OneY.PairPTO.Native.Mixed
