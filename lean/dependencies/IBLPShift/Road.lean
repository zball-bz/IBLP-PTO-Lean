import IBLP030

/-! Literal intervals on the q-path. The list stores exactly the points
strictly between the endpoints, in increasing order. No correctness
assumption on off-path rows is needed. -/
namespace IBLP.Shift
open WF030

structure Qedge (X : Diagram) (a b : Nat) : Prop where
  lt : a<b
  bound : b≤X.length
  father : (line X b).father=a

inductive Road (X : Diagram) (a : Nat) : List Nat → Nat → Prop where
  | last {b} : Qedge X a b → Road X a [] b
  | more {T y z} : Road X a T y → Qedge X y z → Road X a (T++[y]) z

variable {X Y : Diagram} {a b c n m i j : Nat} {T : List Nat} {r : Line}
theorem Qedge.lift (e : Qedge X a b) (p : X <+: Y) : Qedge Y a b := by
  refine ⟨e.lt, Nat.le_trans e.bound p.length_le,?_⟩
  rw [lineInitial p e.bound (by have:=e.lt;omega),e.father]

theorem Road.lift (d : Road X a T b) (p : X <+: Y) : Road Y a T b := by
  induction d with
  | last e => exact .last (e.lift p)
  | more _ e ih => exact .more ih (e.lift p)

theorem Road.ends (d : Road X a T b) : a<b ∧ b≤X.length := by
  induction d with
  | last e => exact ⟨e.lt,e.bound⟩
  | more _ e ih => exact ⟨Nat.lt_trans ih.1 e.lt,e.bound⟩

theorem Road.points (d : Road X a T b) : ∀ i∈T, a<i ∧ i<b := by
  induction d with
  | last _ => simp
  | @more T y z f e ih =>
    intro i h
    rcases List.mem_append.mp h with r|r
    · exact ⟨(ih _ r).1,Nat.lt_trans (ih _ r).2 e.lt⟩
    rw [List.mem_singleton.mp r];exact ⟨f.ends.1,e.lt⟩

theorem Road.strict (d : Road X a T b) : T.Pairwise (·<·) := by
  induction d with
  | last _ => simp
  | more f _ ih =>
    exact List.pairwise_append.mpr ⟨ih,by simp, fun i hi j hj =>
      (List.mem_singleton.mp hj).symm ▸ (f.points _ hi).2⟩

theorem Road.inside_eq (d : Road X a T b) {m : Nat} (hi : b≤m) :
    (inside X a m b).reverse=T := by
  induction d generalizing m with
  | @last b e =>
    have := e.lt
    cases m with
    | zero => omega
    | succ k => rw [inside,e.father,if_pos (Nat.le_refl _)];rfl
  | @more T y z f e ih =>
    have := e.lt
    cases m with
    | zero => omega
    | succ k =>
      rw [inside,e.father,if_neg (Nat.not_le_of_lt f.ends.1),List.reverse_cons,ih (by omega)]

theorem Road.gap_eq (d : Road X a T b) (c n : Nat) :
    gap X (quad c a b n)=T := by
  rw [gap,if_neg (by simp [quad])]
  exact d.inside_eq (Nat.le_refl _)

theorem Road.data (d : Road X a T b) (p : c<a) (q : b<n) :
    FamilyData (quad c a b n) n T := by
  have h := quad.form p d.ends.1 q
  exact familyShape h.toShape h.large h.size ⟨d.strict,d.points⟩

theorem fam_len (n : Nat) (r : Line) (T : List Nat) :
    (family n r T).length=T.length+1 := by
  rw [familyAll,List.length_map,List.length_range]

theorem fam_line (X : Diagram) (e : X.length+1=n) (r : Line) (l : i≤T.length) :
    line (X++family n r T) (n+i) = native n r T i := by
  subst n
  rw [lineApp _ _ rfl,familyAll,List.getElem?_map,List.getElem?_range (by omega)]
  rfl

theorem Road.entry (d : Road X a T b) (p : c<a) (e : X.length+1=n) :
    Qedge (X++family n (quad c a b n) T) b n := by
  have low := d.ends.2
  refine ⟨by omega,by rw [List.length_append, fam_len];omega,?_⟩
  have h := d.data p (show b<n by omega)
  have v : line (X++family n (quad c a b n) T) n = native n (quad c a b n) T 0 :=
    fam_line (T:=T) (i:=0) X e _ (Nat.zero_le _)
  rw [v,h.father]
  rfl

theorem last_new (X : Diagram) (r : Line) (e : X.length+1=n) :
    line (X++[r]) n=r := by
  subst n
  exact lineApp X [r] rfl 0

theorem Qedge.single (X : Diagram) (r : Line) (e : X.length+1=n)
    (lt : a<n) (q : r.father=a) : Qedge (X++[r]) a n := by
  exact ⟨lt,by simp [←e],(congrArg Line.father (last_new X r e)).trans q⟩

end IBLP.Shift
