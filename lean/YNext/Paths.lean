import YNext.Families

/-! Exact concatenation of the transported parent intervals. The last
vertex is included to make the block-by-block list formula literal. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y Z : Diagram} {r : Line} {x y z i j v n m a b u c : ℕ} {k : Block}

variable {S T : List ℕ}

theorem Under.road (h : Under X x y) (l : x<y) : Road X x (inner X x y) y := by
  induction h with
  | refl => exact (Nat.lt_irrefl _ l).elim
  | @step u v a e ih =>
    rcases a.le.eq_or_lt with b|b
    · subst u;rw [e.inner];exact .last e
    have w := (ih b).more e
    rw [inner,w.inside_eq le_rfl]
    exact w

theorem under_of_road (h : Road X x S y) : Under X x y := by
  induction h with
  | last e => exact .one e
  | more _ e ih => exact ih.step e

theorem join_road (a : Road X x S y) (b : Road X y T z) :
    Road X x (S++[y]++T) z := by
  induction b with
  | last e => rw [List.append_nil];exact a.more e
  | more _ e ih => rw [←List.append_assoc];exact ih.more e

namespace Exact
def arc (k : Block) (v : ℕ) :=
  inner (out k) (k.φ (k.row v).father) (k.φ v) ++ [k.φ v]
def piece (k : Block) (v : ℕ) :=
  List.range' (k.φ (k.row v).father+1) (width k v) ++ [k.φ v]

variable (h : AtBlock k)
include h

theorem chain (d : Road k.X x S y) (hi : y<k.X.length) (g : CanSend k.C y) :
    inner (out k) (k.φ x) (k.φ y) ++ [k.φ y] = (S++[y]).flatMap (arc k) := by
  induction d with
  | last e =>
    simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [arc,Block.row,e.father]
  | @more T u v a e ih =>
    have low := e.lt.trans hi
    have gu := can_edge h e g
    have gx := can h (under_of_road a) gu
    have first := (transport h (under_of_road a) low gu).road (h.toSetUp.strict gx gu a.ends.1)
    have last := (transport h (Under.one e) hi g).road (h.toSetUp.strict gu g e.lt)
    have ab := join_road first last
    rw [List.flatMap_append,←ih low gu]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [arc,Block.row,e.father,show inner (out k) (k.φ x) (k.φ v)=_ from ab.inside_eq le_rfl,
      List.append_assoc]

theorem chain_high (d : Road k.X x S y) (lo : k.P≤x) (hi : y<k.X.length) :
    inner (out k) (k.φ x) (k.φ y) ++ [k.φ y] = (S++[y]).flatMap (piece k) := by
  have a := d.ends.1
  rw [chain h d hi (fun _ e => (Nat.not_lt_of_ge (lo.trans a.le) e).elim)]
  have same : ∀ v, v∈S++[y] → arc k v=piece k v := by
    intro v m
    have z : x<v ∧ v≤y := by
      rcases List.mem_append.mp m with q|q
      · exact ⟨(d.points _ q).1,(d.points _ q).2.le⟩
      rw [List.mem_singleton.mp q];exact ⟨a,le_rfl⟩
    exact congrArg (· ++ [k.φ v]) (inserted h (lo.trans z.1.le) (z.2.trans_lt hi)).inner_eq
  exact List.flatMap_congr same

theorem child_room (lo : k.P≤v) (hi : v<k.X.length) :
    width k v≤(k.pad (k.row v).father).length := by
  rcases Nat.eq_zero_or_pos (width k v) with e|e
  · rw [e];omega
  exact (child_full h lo hi e).2.le

theorem preceding (lo : k.P≤v) (hi : v<k.X.length) (a : Qedge k.X x v)
    (g : CanSend k.C y) (u : x<y) :
    (line (out k) (k.φ v)).father<k.φ y := by
  rw [parent_width h lo hi,Block.row,a.father]
  rcases Nat.lt_or_ge x k.P with f|f
  · have e : width k v=0 := old_width h lo hi (by rw [Block.row,a.father];exact f)
    rw [e,Nat.add_zero]
    exact h.toSetUp.strict (can_edge h a (fun _ q => (lo.not_gt q).elim)) g u
  have le := child_room h lo hi
  rw [Block.row,a.father] at le
  have q : k.φ (x+1)≤k.φ y := by
    rcases (show x+1≤y from u).eq_or_lt with w|w
    · rw [w]
    exact (h.toSetUp.strict (fun _ z => (Nat.not_lt_of_ge (f.trans (Nat.le_succ _)) z).elim) g w).le
  rw [h.step f] at q
  omega

theorem early_back (h0 : y<k.P) (gx : CanSend k.C x) (g : CanSend k.C y)
    (l : x≤y) (d : Under (out k) (k.φ x) (k.φ y)) :
    Under k.X x y := by
  have cap : k.P<k.X.length := h.room
  have a : k.A≤k.P := h.ctrl.minimum
  have back : ∀ i j, j<k.X.length → Under (out k) i j → Under k.X i j := by
    intro i j u t
    exact (t.trim h.retained (by rw [List.length_dropLast];omega)).extend (List.dropLast_prefix _)
  rcases lt_or_ge x k.A with e|e
  · rw [h.old _ e] at d
    rcases lt_or_ge y k.A with b|b
    · rw [h.old _ b] at d
      exact back _ _ (h0.trans cap) d
    have v : k.A≤k.φ y := by
      have f : k.A-1<k.A := by omega
      have c := h.toSetUp.strict (i:=k.A-1) (by
        intro w _
        exact (f.not_ge w).elim) g (by omega)
      rw [h.old _ f] at c
      omega
    exact (back _ _ (by omega) (planar h.out_std d e.le v)).trans
      (planar h.std ((control h).filled _ h.ctrl.minMem) b (h0.trans cap).le)
  exact planar h.std ((control h).filled _ (List.mem_of_mem_take (gx e (l.trans_lt h0))))
    l (h0.trans cap).le

theorem pull (gx : CanSend k.C x) (gy : CanSend k.C y) (hi : y<k.X.length)
    (d : Under (out k) (k.φ x) (k.φ y)) : Under k.X x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have l : x≤y := le_of_not_gt (fun q => d.le.not_gt (h.toSetUp.strict gy gx q))
    rcases l.eq_or_lt with rfl|lt
    · exact .refl
    rcases Nat.lt_or_ge y k.P with u|u
    · exact early_back h u gx gy l d
    have e := (original h u hi).father
    have m := (row h u hi).father
    have t := d.pop m (h.toSetUp.strict gx gy lt)
    have a : x≤(k.row y).father := le_of_not_gt fun w => t.le.not_gt (preceding h u hi e gx w)
    have b := can_edge h e gy
    have z : k.φ x≤k.φ (k.row y).father := by
      rcases a.eq_or_lt with eq|eq
      · rw [eq]
      exact (h.toSetUp.strict gx b eq).le
    exact (ih _ e.lt b (e.lt.trans hi) (d.left (edge h u hi) z)).step e

theorem exact_under (gx : CanSend k.C x) (gy : CanSend k.C y) (hi : y<k.X.length) :
    Under (out k) (k.φ x) (k.φ y) ↔ Under k.X x y :=
  ⟨pull h gx gy hi,fun u => transport h u hi gy⟩

#print axioms chain_high
#print axioms exact_under
end Exact
end YNext
