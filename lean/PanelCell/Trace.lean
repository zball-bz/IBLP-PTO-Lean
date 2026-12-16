import PanelCell.Work

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Numerical version of the low/high star test for a literal chain.
See IBLP030, Gate.star and Gate.retain. No position order or
surrogate graph is attached to these numerical boards. -/
open Encodable IBLP IBLP.WF030
namespace Ordinary
variable {k s b r x y z i v : ℕ}

theorem walk_steps {g : IBLP.Diagram} {t : ℕ}
    (a : t<x) (e : (IBLP.line g x).pivot=t) (d : descends genuine (encode g) b x) :
    Strand (IBLP.line g) t x b := by
  obtain ⟨l,n,p,q,h⟩ := d
  have j : ∀ i : ℕ, i<n → Nat.lt (nth genuine l (i+1)) (nth genuine l i) ∧
      (IBLP.line g (nth genuine l i)).pivot=nth genuine l (i+1) := by
    intro i b
    have z := h i ((lt_std ..).mpr b)
    rw [lt_std,pivot_std,row_std,rowCode,History.diagram_encode,read_code,succ_std] at z
    exact z
  have u : ∀ m : ℕ, m≤n → Strand (IBLP.line g) t x (nth genuine l (n-m)) := by
    change ℕ at n
    intro m
    induction m with
    | zero => intro _;rw [Nat.sub_zero,q];exact .last a e
    | succ m ih =>
      intro l0
      have v := j (n-(m+1)) (by omega)
      rw [show n-(m+1)+1=n-m by omega] at v
      exact .step v.1 v.2 (ih (by omega))
  have t0 := u n le_rfl
  rw [Nat.sub_self] at t0
  exact p ▸ t0

theorem strand_of {T : IBLP.Diagram} (h : strand genuine (encode T) x y b) :
    Strand (IBLP.line T) x y b := by
  obtain ⟨l,a,d⟩ := h
  rw [lt_std] at l
  rw [pivot_std,row_std,rowCode,History.diagram_encode,read_code] at a
  exact walk_steps l a d

theorem star_of (f : Gate genuine k s) (h : GoodStar genuine k x) :
    IBLP.WF030.GoodStar (blockAt k).X x := by
  obtain ⟨a,t,l,z⟩ := h
  rw [change_std,ctrl_std,marks_std,read_code,occurs_std,read_nums] at a
  rw [le_std,P_std] at l
  rw [change_std] at z
  have e := f.realize.canonical
  rw [Canonical,norm_std] at e
  exact ⟨a,t,l,strand_of (T:=(blockAt k).X) (by
    change strand genuine (encode (History.diagram (X genuine k))) _ _ _
    rw [e];exact z)⟩

/-- At the first exit dropping below the pivot, the low alternative
comes with an actual star certificate whenever it remains in the moved zone. -/
theorem stars (w : Route genuine s) (g : Gate genuine k s) (h : Ray genuine s y y b) :
    (∃ t, (blockAt k).P≤t ∧ Strand (line (blockAt k).X) (q genuine s y) t b) ∨
    (∃ z, Meet (blockAt k).X z b ∧ Nat.lt (q genuine s y) z ∧ y<(blockAt k).A ∧
      (z<(blockAt k).A ∨ IBLP.WF030.GoodStar (blockAt k).X z)) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    obtain ⟨m,a,d⟩ := h.active
    have f := w.link _ m a
    have p0 := (lt_std ..).mp f.pLt
    rcases lt_or_ge b (blockAt k).P with l|l
    · have u : @LT.lt _ (numLt genuine) b (P genuine k) := by rw [lt_std,P_std];exact l
      have z0 := (lt_std ..).mp ((g.hotBelow w m a u).2)
      rw [base_std] at z0
      have j := (h.incoming w).lt
      have q0 := (h.info w).2.2.2.2
      refine .inr ⟨b,.base l,Nat.lt_trans ((lt_std ..).mp j) ((lt_std ..).mp q0),
        Nat.lt_of_le_of_lt ((le_std ..).mp d) z0,?_⟩
      rcases lt_or_ge b (blockAt k).A with t|t
      · exact .inl t
      exact .inr (star_of g (g.marked _ m (by rw [le_std,base_std];exact t) u a))
    have r0 : (line (blockAt k).X b).pivot=p genuine s b := by
      rw [p_std]
      have q0 := (gate_frame w.stem g).oldLine (Nat.zero_lt_of_lt p0) (by
        exact (Ordinary.frame w.stem).bounded m)
      exact congrArg Line.pivot q0
    rcases h.cases w with eq|⟨_,u⟩
    · rw [←eq,f.source.qeq]
      exact .inl ⟨b,l,.last p0 r0⟩
    rcases ih _ p0 u with ⟨t,c,r⟩|⟨z,e,b,q0,p⟩
    · exact .inl ⟨t,c,.step p0 r0 r⟩
    exact .inr ⟨z,.hop l p0 r0 e,b,q0,p⟩

theorem retain (w : Route genuine s) (g : Gate genuine k s)
    (lo : (blockAt k).P≤v) (hi : v<(blockAt k).X.length)
    (mb : b∈((blockAt k).row v).marks)
    (px : ((blockAt k).row v).paired b=q genuine s y)
    (py : ((blockAt k).row v).afterPaired b=y) (h : Ray genuine s y y b) :
    (blockAt k).retains v b := by
  have a := (real_block g).toSetUp
  apply Block.SetUp.basicMark
  rcases stars w g h with ⟨_,l,u⟩|⟨z,e,l,r,d⟩
  · exact a.highKept lo hi mb (px.symm ▸ u) l
  refine a.lowKept lo hi mb e (px.symm ▸ l) ?_
  rw [py];exact d.imp id (fun t => ⟨r,t⟩)

#print axioms retain
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
