import YNext.Width
import IBLPShift.Tape

/-! The physical order is a preorder enumeration of the penultimate
point tree on every 030 descendant. No visible-path restriction. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y Z : Diagram} {r : Line} {x y z i j v n m a b u c : ℕ} {k : Block}


theorem shelter (p : Path D X) (h : Site X i) (l : (line X i).father<j) (u : j< i) :
    (line X i).father≤(line X j).father := by
  have top := p.trans (Path.ofPrefix (prefix_at h.1 h.2))
  have s := sound030Route.cover _ _ top
  have b : j≤(X.take (i-1)).length := by rw [List.length_take];have:=h.2;omega
  rw [lineInitial (List.take_prefix (i-1) X) b (Nat.zero_lt_of_lt l)]
  exact s _ l b

theorem edge_below (p : Path D X) (e : Qedge X x z) (l : x≤y) (u : y≤z) : Under X x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases u.eq_or_lt with h|h
    · rw [h];exact .one e
    rcases l.eq_or_lt with v|v
    · rw [←v];exact .refl
    have g := (Regular.of_path p (i:=y)
      ⟨Nat.zero_lt_of_lt v,u.trans e.bound⟩).father
    have b : x≤(line X y).father := by
      rw [←e.father] at v ⊢
      exact shelter p ⟨Nat.zero_lt_of_lt e.lt,e.bound⟩ v h
    exact (ih _ g.lt b (g.lt.le.trans u)).step g

theorem planar (p : Path D X) : Planar X := by
  intro x y z path l u
  induction path with
  | refl => rw [Nat.le_antisymm l u];exact .refl
  | @step m n h e ih =>
    rcases le_total y m with a|a
    · exact ih a
    exact h.trans (edge_below p e a u)

theorem Planar.subtree (p : Planar X) (h : Under X x y) (u : y<z)
    (e : Under X a z) (l : a≤x) : Under X a y := p e (l.trans h.le) u.le

theorem Planar.stops (p : Planar X) (g : ¬Under X x y) (l : x≤y)
    (u : y≤z) : ¬Under X x z := fun h => g (p h l u)

theorem parent_bound (p : Path D X) (h : Under X x z) (l : x<y) (u : y≤z)
    (b : z≤X.length) : x≤(line X y).father :=
  ((planar p h l.le u).pop (Regular.of_path p (i:=y)
    ⟨Nat.zero_lt_of_lt l,u.trans b⟩).father l).le

theorem fork_case (e : Qedge X x y) (f : Qedge X x z) (l : y<z) :
    ¬Under X y z := by
  intro h
  exact e.lt.not_ge (h.pop f l).le

#print axioms shelter
#print axioms planar
end YNext
