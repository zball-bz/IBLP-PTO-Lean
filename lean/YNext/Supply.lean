import YNext.Credit

/-! A single edge can pay for an arbitrary finite run of additional
positions. Old parameters below the cut stay fixed, all new positions
lie above them, and each new sender has full credit on every lower
band to all later positions in the run. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Classical

noncomputable def pinLast (f : Name r H → Name r H) (y : Name r H) (a : Name r H) :=
  if a=y then y else f a

namespace Pull
variable (e : Pull S x y p f)
include e

omit e in
theorem binder (l : a<y) : pinLast f y a=f a := if_neg l.ne

theorem keep (loan : Cost p x y) (s : Below S y) : Compress S y p (pinLast f y) := by
  have z : pinLast f y y=y := if_pos rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a m b n u
    have v := u.trans_le (s _ n)
    rw [binder v]
    rcases (s b n).eq_or_lt with h|h
    · subst b;rw [z];exact (e.down _ m).trans_lt v
    rw [binder h]
    exact e.strict _ m _ n u
  · intro a m
    rw [pinLast];split
    next h => rw [h]
    exact e.down _ m
  · intro a q
    rw [pinLast,e.pins _ q];split <;> simp_all
  · intro a m q
    rw [pinLast];split
    next h => rwa [←h]
    exact e.active _ m q
  · intro q a b h m n l t
    have w : q.map (pinLast f y)=q.map f := by
      rw [Fee.map,Fee.map,binder (t.root.trans_lt (t.lt.trans l))]
    rw [w,binder l,binder (t.lt.trans l)]
    exact e.internal _ _ _ h m n l t
  intro q a h m v d
  have w : q.map (pinLast f y)=q.map f := by
    rw [Fee.map,Fee.map,binder (d.root.trans_lt d.lt)]
  rw [w,binder d.lt,z]
  have q1 := e.last _ _ h m v d
  rw [e.cut] at q1
  have q2 : (q.map f).Before p := by
    rcases v with v|⟨u,v⟩
    · exact .inl v
    exact .inr ⟨u,(e.down _ h).trans_lt v⟩
  exact q1.follow (loan.cheaper q2 (q1.root.trans q1.lt.le))

end Pull

def Strong (k : ℕ) (x y : Name r H) :=
  x.free ∧ x<y ∧ ∀ i, i<k → Cost ⟨i,x⟩ x y

namespace Strong

theorem to_cheap (a : Strong k x y) (l : i<k) (u : z≤x) : Cost ⟨i,z⟩ x y := by
  rcases u.eq_or_lt with rfl|g
  · exact a.2.2 _ l
  exact Window.Use.weaker (a.2.2 _ l) (Name.less.mp g)

theorem trans (a : Strong k x y) (b : Strong k y z) : Strong k x z :=
  ⟨a.1,a.2.1.trans b.2.1,fun _ h => (a.2.2 _ h).follow (b.to_cheap h a.2.1.le)⟩

theorem of_loan (g : Cost p x y) : Strong p.band x y :=
  ⟨g.left,g.lt,fun _ h => Window.Use.down g h⟩

theorem insert_before (loan : Cost p x y) (earlier : ∀ a∈S, a<x) :
    ∃ z, Strong p.band z x ∧ ∀ a∈S, a<z ∧ (Strong p.band a x → Strong p.band a z) := by
  have t : Below (insert x S) y := by
    intro a h
    rcases Finset.mem_insert.mp h with rfl|u
    · exact loan.lt.le
    exact (earlier a u).le.trans loan.lt.le
  obtain ⟨f,h⟩ := transfer loan t
  have m : x∈insert x S := Finset.mem_insert_self ..
  refine ⟨f x,⟨h.active _ m loan.left,h.low _ m loan.lt,?_⟩,?_⟩
  · intro i e
    have q := h.last ⟨i,x⟩ x m m (.inl e) ((of_loan loan).2.2 i e)
    rw [h.cut] at q
    exact q
  intro a u
  have l := earlier a u
  have v := h.strict _ (Finset.mem_insert_of_mem u) _ m l
  rw [h.fixed _ l] at v
  refine ⟨v,fun w => ⟨w.1,v,?_⟩⟩
  intro i q
  have m' : a∈insert x S := Finset.mem_insert_of_mem u
  have f' := h.internal ⟨i,a⟩ a x m' m' m loan.lt (w.2.2 i q)
  change Cost ⟨i,f a⟩ (f a) (f x) at f'
  rwa [h.fixed _ l] at f'

theorem supply (loan : Cost p x y) (earlier : ∀ a∈S, a<x) (n : ℕ) :
    ∃ t : ℕ→Name r H, t n=x ∧ (∀ j, j≤n → ∀ a∈S, a<t j) ∧
      ∀ i j, i<j → j≤n → Strong p.band (t i) (t j) := by
  induction n with
  | zero => exact ⟨fun _ => x,rfl,fun _ _ => earlier,by intro i j l h;omega⟩
  | succ n ih =>
    obtain ⟨t,e,u,a⟩ := ih
    let U := S ∪ (Finset.range n).image t
    have b : ∀ z∈U, z<x := by
      intro z m
      rcases Finset.mem_union.mp m with l|l
      · exact earlier _ l
      obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp l
      exact ((a _ _ (Finset.mem_range.mp h) le_rfl).2.1).trans_eq e
    obtain ⟨v,w,m⟩ := insert_before loan b
    have g : ∀ i, i<n → Strong p.band (t i) v := by
      intro i l
      have v := m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_range.mpr l)))
      exact v.2 (by rw [←e];exact a _ _ l le_rfl)
    refine ⟨fun j => if j<n then t j else if j=n then v else x,by simp,?_,?_⟩
    · intro j l c q
      dsimp only
      split
      next u' => exact u _ u'.le _ q
      split
      · exact (m _ (Finset.mem_union_left _ q)).1
      exact earlier _ q
    intro i j h hj
    dsimp only
    split_ifs <;> first | exact w | exact a i j h (by omega) | exact g i (by omega) |
      exact (g i (by omega)).trans w | omega

end Strong
#print axioms Strong.supply
#print axioms Pull.keep
end YNext.Priced
