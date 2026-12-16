import TR.CrossScan

/-! After each scan the new anchor has exactly the concatenated
parent path. This gives the length of every A staircase. -/
namespace IBLP.Shift.TR.Cross
open WF030
variable {T V : Diagram} {a b c d x y i e : ℕ} {P Q : List ℕ}

theorem transport_edge (s : Skeleton T) (l : 1<a) (h : a≤V.length)
    (u : Qedge (base++T) x y) (p : 3≤x) :
    Qedge (extend T V a) (port a (V.length+1) (rise V a) x)
      (port a (V.length+1) (rise V a) y) := by
  have t := u.lt
  have w := u.bound
  rw [List.length_append,show base.length=3 by rfl] at w
  have f (v : ℕ) (g : 3<v) : port a (V.length+1) (rise V a) v =
      V.length+1+rise V a+(v-3) := by unfold port;split_ifs <;> omega
  refine ⟨port_mono l (by omega) _ t,by rw [f _ (by omega),extend_len];omega,?_⟩
  obtain ⟨i,o⟩ : ∃ i, y=3+i := ⟨y-3,by omega⟩
  subst y
  have z := u.father
  rw [line_base (by omega)] at z
  rw [extend,view_tail _ _ _ _ _ _ (by omega) (by omega) (front_len _ _),
    (pushed ..).father (s.row _ (by omega) (by omega)).sh,z]

theorem along (s : Skeleton T) (l : 1<a) (h : a≤V.length)
    (u : Road (base++T) 3 Q y)
    (v : Road (extend T V a) 1 P (V.length+1)) :
    Road (extend T V a) 1
      (P++[V.length+1]++Q.map (port a (V.length+1) (rise V a)))
      (port a (V.length+1) (rise V a) y) := by
  induction u with
  | last z =>
    rw [List.map_nil,List.append_nil]
    exact v.more (transport_edge s l h z le_rfl)
  | @more S x t d g ih =>
    rw [List.map_append,List.map_singleton,←List.append_assoc]
    exact ih.more (transport_edge s l h g d.ends.1.le)

theorem next_road (s : Skeleton T) (u : Road (base++T) 3 Q (3+e))
    (v : Road V 1 P a) :
    Road (extend T V a) 1
      (P++[a]++[V.length+1]++Q.map (port a (V.length+1) P.length))
      (destination V a e) := by
  have l := v.ends
  have eq : opening V a=P := v.gap_eq _ _
  have edge : Qedge (front V a) a (V.length+1) := by
    rw [front,eq];exact v.entry (by decide) rfl
  have r : Road (extend T V a) 1 (P++[a]) (V.length+1) :=
    ((v.lift (show V <+: front V a from List.prefix_append _ _)).more edge).lift
       (List.prefix_append _ _)
  have d := along s l.1 l.2 u r
  have w := u.ends.1
  have f : port a (V.length+1) (rise V a) (3+e)=destination V a e := by
    unfold port destination;split_ifs <;> omega
  rw [f,rise,eq] at d
  exact d

theorem count (s : Skeleton T) (u : Road (base++T) 3 Q (3+e))
    (v : Road V 1 P a) (n : ℕ) :
    2*(crossed T e V a n).length + n*(Q.length+2) =
       2*V.length + 2*n*(T.length+1+P.length) + n*n*(Q.length+2) := by
  induction n generalizing V a P with
  | zero => simp [crossed]
  | succ n ih =>
    have z := ih (next_road s u v)
    have f : opening V a=P := v.gap_eq _ _
    simp only [List.length_append,List.length_singleton,List.length_map,extend_len,rise,f] at z
    rw [crossed]
    rw [Nat.succ_mul n (Q.length+2),←Nat.add_assoc,z]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
    omega

theorem initial_layout (n e : ℕ) :
    layout (tail n) Tiles.root2 e 2 3 =
      layers n++[start (3+e) ((layers n).length+1)] := by
  rw [layout,rawGroup,band0,split,List.length_append,show base.length=3 by rfl,control,start,
    Nat.add_assoc 3 (tail n).length 1];rfl

theorem crossing (n e m : ℕ) (h : 0<e) (l : e≤(tail n).length) :
    op (layers n++[start (3+e) ((layers n).length+1)]) (m+2) =
    crossed (tail n) e (layers n) (3+e) (m+1) := by
  let Q := layers n++[start (3+e) ((layers n).length+1)]
  have u := bare_law (valid n) Tiles.root2 (a:=2) (b:=3) (by decide) (by decide)
      rfl l (m+1)
  have g : Tiles.root2++rawGroup (tail n) 2 3=layers n := by rw [rawGroup,band0,split];rfl
  have size : (layers n).length=3+(tail n).length := by rw [split,List.length_append];rfl
  rw [initial_layout,g,←Nat.add_assoc 3 (tail n).length 1,←size] at u
  have p : 0<(active Q).pivot := by
    rw [show active Q=start (3+e) ((layers n).length+1) by simp [active,Q]]
    exact Nat.zero_lt_succ _
  rw [expand_op p,expand,u,List.dropLast_concat,List.length_append,List.length_singleton,
    Nat.add_sub_cancel,List.drop_left]
  exact scan_law (valid n) (by omega) (by omega) (by simp) l h (m+1)

#print axioms next_road
#print axioms crossing
#print axioms count
end IBLP.Shift.TR.Cross
