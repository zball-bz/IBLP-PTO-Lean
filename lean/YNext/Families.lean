import YNext.Plane

/-! Every positive paired insertion uses the *whole* matching family.
A reply on the prefix immediately preceding a visible row witnesses
the equality. Hidden rows are dealt with by their NextRow equations. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y Z : Diagram} {r : Line} {x y z i j v n m a b u c : ℕ} {k : Block}

namespace Exact
variable (h : AtBlock k)
include h

theorem zones : Board.Zones k (k.X.length-1) := by
  obtain ⟨W,m⟩ := k
  have ne := List.ne_nil_of_length_pos h.ne
  obtain ⟨Y,r,e⟩ : ∃ Y r, W=Y++[r] :=
    ⟨W.dropLast,W.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  subst W
  have p : 0<r.pivot := by
    have q := h.pos
    rw [lastLine] at q;exact q
  have len : (Y++[r]).length-1=Y.length := by simp
  change Board.Zones _ ((Y++[r]).length-1)
  rw [len]
  exact sound030Route.blocks _ _ h.std p _

theorem visible {s t : Board} (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b)
    (position : s.nxt=v) (c : Board.Connects s (k.row v)) (r : Block.Reply s k t)
    (ne : k.fill v b≠[]) :
    (k.fill v b).length=(k.pad b).length := by
  obtain ⟨edge,go⟩ := c _ _ _ w
  have pre : t.raw <+: out k := by
    have g := h.front_out p.lo p.hi.le
    rw [r.raw,Block.done]
    rw [←position] at g
    exact g
  have e : k.fill v b=k.mid s t y := by
    rw [fill h p w,Block.mid,edge.qeq]
    exact extendInner pre r.out.rows (t.bounded (r.icon edge.right).on)
  have wz : 0<y := Nat.zero_lt_of_lt edge.lt
  have cold : s.slot y=0 := by
    by_contra q
    exact ne (e.trans (r.short edge.right wz q))
  have high : k.A≤y := by
    by_contra! l
    exact ne (e.trans (r.narrow edge.right wz l))
  obtain ⟨g,a⟩ := go cold
  rw [r.rayPad a high,e]

theorem filled (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b)
    (ne : k.fill v b≠[]) : (k.fill v b).length=(k.pad b).length := by
  induction v using Nat.strongRecOn generalizing x y b with
  | ind v ih =>
    have q : k.P≤b := le_of_not_gt fun l => ne (h.empty_fill p w l)
    have u := w.old p.shape.toShape
    have vm := p.hi
    rcases zones h v (q.trans_lt u) (by omega) with t|next|⟨s,t,g,c,e⟩
    · have k0 := h.small_parent p.lo p.hi t
      rw [h.parent p] at k0
      have z : (k.fill v (k.row v).father).length=0 := by omega
      have e : b=(k.row v).father := by
        obtain ⟨i,l,_,_,rfl⟩ := w
        rw [show i=(k.row v).count-2 by omega]
        exact p.shape.dstFather p.shape.size
      exact (ne (e.symm ▸ List.length_eq_zero_iff.mp z)).elim
    · rcases next.cells.mp w with old|⟨rfl,rfl,rfl⟩
      · have l := old.old next.form.toShape
        have pv := h.complex (q.trans l.le) (by omega) next.form.large
        have a : k.fill v b=k.fill (v-1) b := (fill h p w).trans (fill h pv old).symm
        rw [a];exact ih _ (by omega) pv old (a ▸ ne)
      rw [h.pad_eq q (by omega),if_neg next.form.large.ne',fill h p w]
    exact visible h p w g c e ne

theorem full_width (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b)
    (z : 0<width k y) :
    k.P≤b ∧ width k y=(k.pad b).length := by
  have e := fill_width h p w
  have ne : k.fill v b≠[] := fun d => by rw [d,List.length_nil] at e;omega
  exact ⟨le_of_not_gt fun l => ne (h.empty_fill p w l),e.symm.trans (filled h p w ne)⟩

theorem child_full (lo : k.P≤v) (hi : v<k.X.length) (z : 0<width k v) :
    k.P≤(k.row v).father ∧ width k v=(k.pad (k.row v).father).length := by
  have r := h.source lo hi.le
  have ne : (k.row v).period≠1 := fun q =>
    z.ne' (thin_width h lo hi (r.kind.1 q))
  have p := h.complex lo hi (by have:=r.sh.pos;omega)
  rw [pivot h p] at z ⊢
  exact full_width h p p.shape.stop z

theorem parent_ends (lo : k.P≤v) (hi : v<k.X.length) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father ∨
    (line (out k) (k.φ v)).father=k.φ (k.row v).father+(k.pad (k.row v).father).length := by
  rw [parent_width h lo hi]
  rcases Nat.eq_zero_or_pos (width k v) with z|z
  · exact .inl (by rw [z,Nat.add_zero])
  right;rw [(child_full h lo hi z).2]

#print axioms filled
#print axioms full_width
#print axioms child_full
#print axioms parent_ends
end Exact
end YNext
