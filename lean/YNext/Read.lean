import YNext.Terminal
import YCompare.Comparison

/-! Reading every step of a word whose only active layer is layer
zero, with *arbitrary* fixed row bound. This includes every strict
descendant of [1,3]. In particular there is no zero-payment restriction. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

open OneY OneY.PairPTO.Native WF030
open OneY.Numeric (findBadRoot findBadRoot_sound badAtTerminalContext GeneratedExpr
  expandedMountain_active expandValues_height_of_badRoot expandValues_parent_of_badRoot
  expandValues expandValues_of_badRoot reconstructedValues_length)
variable {u₀ : ZeroY.Expr}

def Bounded (H : ℕ) (s : ZeroY.Expr) :=
  ∀ i, i<s.values.length → (level (word s) 0).height i ≤ H

def Read (H : ℕ) (s : GeneratedExpr) (X : Diagram) :=
  Path IBLP.D X ∧ Audit X ∧ Shallow 1 s.val ∧ Bounded H s.val ∧
    ∃ f, Display X s.val.values.length H f (parents s.val)

theorem Display.congr (a : Display X n H f Q)
    (v : ∀ t j, j<n → V t j=Q t j) : Display X n H f V := by
  refine ⟨a.grid,fun l => a.valid l,?_⟩
  intro i j t b l e
  rw [v _ j b] at e
  exact a.edge b l e

theorem Display.reduce (a : Display X (x+1) H f Q) :
    Display X.dropLast x H f Q := by
  have m (j : ℕ) (l : j<x) : f j H ≤ X.dropLast.length := by
    have u := a.grid.ord (t:=H) l (Nat.lt_succ_self _) le_rfl (le_refl H)
    have v := a.valid (Nat.lt_succ_self _)
    rw [List.length_dropLast]
    omega
  refine ⟨⟨fun l => a.grid.climb (Nat.lt_succ_of_lt l),
    fun l h => a.grid.sep l (Nat.lt_succ_of_lt h)⟩,fun {j} => m j,?_⟩
  intro i j t h l g
  obtain ⟨w,d⟩ := a.edge (Nat.lt_succ_of_lt h) l g
  exact ⟨w,d.trim (List.dropLast_prefix _) (a.grid.pos (Nat.lt_succ_of_lt h) l)
    ((a.grid.le (Nat.lt_succ_of_lt h) l le_rfl).trans (m _ h))⟩

theorem control_descent (p : Path IBLP.D X) (h : Y <+: X)
    (ne : Y ≠ []) (m : ℕ) : Descent (fs Y m) X := by
  have a := Path.ofPrefix h
  have w := sound030.ofPath p
  have l := w.ofPath a
  have r : R Y ≤ R X := by
    rcases pathCases a with e|d
    · exact (congrArg R e.symm).le
    exact (des_lt w d).le
  rcases pathCases (a.trans (fs_path l m)) with e|d
  · exact (((YCompare.fs_lt l ne m).trans_le r).ne (congrArg R e.symm)).elim
  exact d

theorem cap (T : TerminalCopy.Context)
    (h : ∀ i, i<T.coordinates.x → T.mountain.height i ≤ H) (j : ℕ) : T.height j ≤ H := by
  rw [TerminalCopy.Context.height]
  split
  · exact h j (by assumption)
  split
  · exact h _ T.coordinates.root_lt_last
  next e => exact h _ ((T.coordinates.source_bounds _).2.lt_of_ne e)

theorem grow (s : ZeroY.Expr) (m : ℕ)
    (e : findBadRoot s.values s.legal (s.values.length-1) = some ⟨0,k,c⟩)
    (p : Path IBLP.D X) (g : Audit X) (h : Bounded H s) (ne : s.values≠[])
    (d : Display X s.values.length H f (parents s)) :
    Bounded H (Numeric.expand s m) ∧ ∃ Y u, Path IBLP.D Y ∧ Audit Y ∧
      Display Y (Numeric.expand s m).values.length H u (parents (Numeric.expand s m)) ∧
      Descent Y X := by
  let x := s.values.length-1
  let b := (findBadRoot_sound _ _ _ e).2
  let T := badAtTerminalContext (word s) b
  have x0 : x<s.values.length := by have := List.length_pos_iff.mpr ne;unfold x;omega
  have l : k<H := ((level (word s) 0).parent_source b.1).trans_le (h x x0)
  have v : Display X (x+1) H f (parents s) := by rw [show x+1=s.values.length by omega];exact d
  obtain ⟨U,w,o⟩ := v.clip p g l (show parents s k x=some c from b.1)
  have gp := p.trans (Path.ofPrefix w)
  have r := sound030.ofPath gp
  have sub := fs_path r m
  have length : (Numeric.expand s m).values.length=Terminal.pos T m := by
    change (expandValues _ s.legal m).length=_
    rw [expandValues_of_badRoot _ _ _ e,reconstructedValues_length]
    rfl
  constructor
  · intro i it
    have q := expandValues_height_of_badRoot _ _ m e 0 it
    rw [expandedMountain_active _ b] at q
    exact q.trans_le (cap T (fun i d => h i (d.trans x0)) i)
  obtain ⟨u,a⟩ := Terminal.process T o m
  refine ⟨fs U m,u,gp.trans sub,o.cut.toAudit.descend gp sub,?_,
    control_descent p w (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt o.cut.room)) m⟩
  rw [o.cut.exact_fs gp,length]
  apply Display.congr a.drop
  intro t j sj
  have q := expandValues_parent_of_badRoot _ _ m e 0 t (sj.trans_eq length.symm)
  rw [expandedMountain_active _ b] at q
  rw [Terminal.matrix,if_neg sj.ne]
  exact q

theorem advance (pos : 0<H) : YCompare.Forward (Read H) := by
  rintro s X ⟨p,g,sh,h,f,d⟩ ne m
  let x := s.val.values.length-1
  have l := List.length_pos_iff.mpr ne
  have t : x<s.val.values.length := by unfold x;omega
  have y : Shallow 1 (Numeric.expand s.val m) := Shallow.expand sh m
  cases e : findBadRoot s.val.values s.val.legal (s.val.values.length-1) with
  | none =>
    have len : (Numeric.expand s.val m).values.length=x := by
      change (expandValues _ _ m).length=_
      rw [Numeric.expandValues_of_no_parent _ _ _ ((Numeric.findBadRoot_none_iff _ _ _).mp e),
        List.length_take,Nat.min_eq_left (by omega)]
    have a := YCompare.Flat.prefix_agree s.val m
    have b : 0<X.length := (d.grid.pos t (show H-1<H by omega)).trans_le
      (by rw [Nat.sub_add_cancel pos]; exact d.valid t)
    have b' := List.ne_nil_of_length_pos b
    have b0 : Path X X.dropLast := Path.ofPrefix (List.dropLast_prefix _)
    refine ⟨X.dropLast,⟨p.trans b0,g.trim (List.dropLast_prefix _),y,?_,f,?_⟩,.single
      ⟨b',0,IBLP.zero X⟩⟩
    · intro j u
      change j<(Numeric.expand s.val m).values.length at u
      rw [len] at u
      change Numeric.height (word (Numeric.expand s.val m)).row j ≤ H
      rw [a.height u]
      exact h j (u.trans t)
    · change Display X.dropLast (Numeric.expand s.val m).values.length H f _
      rw [len]
      have v : Display X (x+1) H f (parents s.val) := by rw [show x+1=s.val.values.length by omega];exact d
      exact v.reduce.congr (fun i j h => (a.rows i).2 j h)
  | some z =>
    obtain ⟨k,j,c⟩ := z
    have w : k<1 := Shallow.bound sh t (findBadRoot_sound _ _ _ e).2
    obtain rfl : k=0 := by omega
    obtain ⟨q,Y,u,r,t,v,l⟩ := grow _ m e p g h ne d
    exact ⟨Y,⟨r,t,y,q,u,v⟩,l⟩

#print axioms grow
#print axioms advance
end Chart
end YNext
