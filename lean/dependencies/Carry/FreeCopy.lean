import Carry.FreeBoard
import Carry.Flex

/-! Every unrestricted copy has the three-way provenance
required by the bare-cut arithmetic verifier. -/
namespace OneY.PairPTO.Window.Relax.Serial
open Price (old old_of_ge old_of_lt)
open ACA.Geo ACA.Geo.Mixed
open ACA.Geo.Mixed.Standard (num)
variable {d m n c u i k j x y p l a : ℕ} {D : Scores} {w K : Fin (d+m)}

theorem old_row (h : Clean d m n D) (cu : c<u) (hk : k<d+1) (hi : i≤d)
    (xy : x≤y) (yn : y<n) :
    update d D c u k j i (old c u x) (old c u y)=row d c u i D x y := by
  rw [update,row]
  split
  · next e => exact (h.good.2.1 e).copy_old cu xy yn
  exact (Score.copy_old cu xy).trans (Score.updated_above (by omega : k ≤ i))

theorem across (cu : c<u) (hk : k<d+1) (hi : i≤d) (cx : c≤x) (xu : x<u)
    (cy : c≤y) :
    update d D c u k j i x (old c u y)=
       min (min (Prices.cap k j u i) (D i x u)) (row d c u i D c y) := by
  rw [Priority.formula hi (Nat.le_of_lt_succ hk),old_of_ge cy,if_neg (by omega),
    if_neg (not_lt_of_ge cx),if_pos xu,Nat.add_sub_cancel]

theorem former (h : Clean d m n D) (hi : i≤d) (xy : x<y) (yn : y<n)
    (v : p<row d c u i D x y) (b : level d i p=w.val) :
    ∃ q, (board d m).edge (num d n D) w q x y ∧ addr d i p≤old c u q := by
  have l := h.good.1 hi xy.le yn
  rcases hi.eq_or_lt with e|e
  · subst i
    rw [row,if_neg (Nat.lt_irrefl _)] at v
    exact ⟨_,to_edge le_rfl (by omega : p≤x) xy yn v b,by simp [addr]⟩
  have g := Neighbour.pos_row (Nat.zero_le p |>.trans_lt v)
  let t := D i x y-1
  have a : D i x y=t+1 := by unfold t;omega
  rw [row,if_pos e,a,Price.liftPrice_succ] at v
  have b' : level d i t=w.val := by simpa [level,e] using b
  refine ⟨_,to_edge e.le (by omega : t≤x) xy yn (by omega : t<D i x y) b',?_⟩
  simp only [addr,if_pos e]
  exact Nat.le_of_lt_succ v

theorem cheap (ew : level d i p=w.val) (ek : level d k j=K.val)
    (hi : i≤d) (hk : k≤d) (v : p<Prices.cap k j u i) :
    Cheap d w (addr d i p) K (addr d k j) := by
  by_cases h : w<K
  · exact .inl h
  have b : K.val≤w.val := not_lt.mp h
  unfold Prices.cap level at *
  exact .inr ⟨Fin.ext (by split_ifs at * <;> omega),
    by split_ifs at * <;> omega,by unfold addr;split_ifs at * <;> omega⟩

theorem recover (h : Clean d m n D) (cu : c<u) (un : u<n) (hk : k<d+1)
    (ek : level d k j=K.val)
    (v : (board d m).edge (num d (n+(u-c)) (update d D c u k j)) w a x y) :
    (board d m).Source d (num d n D) K (addr d k j) c u (old c u) w a x y := by
  obtain ⟨i,p,hi,px,xy,yn,e,ew,rfl⟩ := of_edge v
  rcases Neighbour.rect xy.le cu un yn with yu|⟨z,l,rfl,rfl,zl,ln⟩|⟨z,rfl,cx,xu,cz,zn⟩
  · rw [keep cu yu] at e
    exact .inl ⟨yu,to_edge hi px xy (yu.trans un) e ew⟩
  · have lt : z<l := (Clock.monotone c u).lt_iff_lt.mp xy
    rw [old_row h cu hk hi zl ln] at e
    obtain ⟨q,b,g⟩ := former h hi lt ln e ew
    exact .inr (.inl ⟨q,z,l,b,rfl,rfl,g⟩)
  rw [across cu hk hi cx xu cz] at e
  have b := Nat.lt_min.mp e
  have l := Nat.lt_min.mp b.1
  refine .inr (.inr ⟨to_edge hi px xu un l.2 ew,
    cheap ew ek hi (Nat.le_of_lt_succ hk) l.1,?_⟩)
  rcases cz.eq_or_lt with e|e
  · exact .inl (by rw [e])
  obtain ⟨q,b',g⟩ := former h hi e zn b.2 ew
  exact .inr ⟨q,z,b',rfl,g⟩

#print axioms recover
end OneY.PairPTO.Window.Relax.Serial
