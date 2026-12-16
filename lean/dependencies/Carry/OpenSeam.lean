import Carry.OpenBoard

/-! Recovery across a new seam uses moving labels for the lower bands and fixed labels for the last band. -/
namespace OneY.PairPTO.Window.Relax.Serial.Wide
open ACA ACA.Geo ACA.Geo.Mixed Encodable
open ACA.Geo.Mixed.Standard (unpack num unpack_num)
open Scripts (Cmd Box Program read pack read_pack cut cutB cutB_pack legal primrec_read primrec_cutB)
variable {d m n z t l h c u i j k x y a p : ℕ} {D : Scores}


open Price (old old_of_ge old_of_lt)
variable {w K : Fin (d+1)}

theorem shift (m c u x : ℕ) :
    old (lift m c) (lift m u) (lift m x) = lift m (old c u x) := by
  unfold old lift
  split_ifs <;> omega

theorem old_fact (h : Clean d m n D) (xy : x<y) (yn : y<n) (k : w.val=d → p<m)
    (v : p<row d c u w.val D x y) :
    ∃ q, (board d).edge (state m (num d n D)) w q (lift m x) (lift m y) ∧
      place m d w.val p ≤ old (lift m c) (lift m u) q := by
  have hi := Nat.le_of_lt_succ w.isLt
  have l := h.good.1 hi xy.le yn
  rcases hi.eq_or_lt with e|e
  · rw [row,if_neg (not_lt.mpr e.ge)] at v
    refine ⟨_,pay (by omega : p≤x) xy yn k v,?_⟩
    rw [place,if_neg (not_lt.mpr e.ge),old_of_lt (show p<lift m c by
      have := k e; unfold lift; omega)]
  have g := Neighbour.pos_row (Nat.zero_le p |>.trans_lt v)
  let t := D w.val x y-1
  have a : D w.val x y=t+1 := by unfold t;omega
  rw [row,if_pos e,a,Price.liftPrice_succ] at v
  refine ⟨_,pay (by omega : t≤x) xy yn (fun b => (e.ne b).elim) (by omega : t<D w.val x y),?_⟩
  simp only [place,if_pos e,shift]
  unfold lift;omega

theorem cheaper (m : ℕ) (l : p<Prices.cap K.val j u w.val) :
    Cheap (d+1) w (place m d w.val p) K (place m d K.val j) := by
  unfold Prices.cap at l
  by_cases a : w<K
  · exact .inl a
  have b : K.val≤w.val := not_lt.mp a
  have e : w=K := Fin.ext (by split_ifs at l <;> omega)
  subst K
  exact .inr ⟨rfl,w.isLt,by unfold place lift;split_ifs at * <;> omega⟩

theorem source (h : Clean d m n D) (cu : c<u) (un : u<n)
    (e : (board d).edge (state m (num d (n+(u-c)) (update d D c u K.val j))) w a x y) :
    (board d).Source (d+1) (state m (num d n D)) K (place m d K.val j) (lift m c) (lift m u)
      (old (lift m c) (lift m u)) w a x y := by
  obtain ⟨X,Y,p,rfl,rfl,rfl,px,xy,yn,high,v⟩ := at_edge e
  have vi := Nat.le_of_lt_succ w.isLt
  have hk := K.isLt
  rcases Neighbour.rect xy.le cu un yn with yu|⟨z,l,rfl,rfl,zl,ln⟩|⟨z,rfl,cx,xu,cz,zn⟩
  · rw [keep cu yu] at v
    exact .inl ⟨by unfold lift; omega,pay px xy (yu.trans un) high v⟩
  · have lt : z<l := (Clock.monotone c u).lt_iff_lt.mp xy
    rw [old_row h cu hk vi zl ln] at v
    obtain ⟨q,b,g⟩ := old_fact h lt ln high v
    exact .inr (.inl ⟨_,_,_,b,(shift _ _ _ _).symm,(shift _ _ _ _).symm,g⟩)
  rw [across cu hk vi cx xu cz] at v
  have b := Nat.lt_min.mp v
  have l := Nat.lt_min.mp b.1
  refine .inr (.inr ⟨pay px xu un high l.2,cheaper m l.1,?_⟩)
  rcases cz.lt_or_eq with lt|eq
  · obtain ⟨q,b',g⟩ := old_fact h lt zn high b.2
    exact .inr ⟨q,_,b',(shift _ _ _ _).symm,g⟩
  exact .inl (by rw [eq,shift])

#print axioms source
end OneY.PairPTO.Window.Relax.Serial.Wide
