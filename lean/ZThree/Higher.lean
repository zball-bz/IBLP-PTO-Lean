import ZThree.ChainLimit

/-! Existence of arbitrarily high positions over the attainable
working universe. The last stage is closed under omega-sequences
because it contains the chosen earlier enumeration and the small
sequence of indices through which each such sequence factors.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T : Space D} {a b c g : Obj D} {r : ℕ} {f : Obj D → Obj D}

theorem MapOn.retarget (p : MapOn a b g) (h : ∀ x y, At g x y → mem y c) : MapOn a c g := by
  refine ⟨?_,fun _ _ _ _ _ _ => p.unique,?_⟩
  · intro z m
    obtain ⟨i,d,y,_,rfl⟩ := p.1 _ m
    exact ⟨_,d,_,h _ _ m,rfl⟩
  intro i m
  obtain ⟨x,_,d⟩ := p.value m
  exact ⟨x,h _ _ d,d⟩

theorem lift_into (h : Working W (r+1) (ordinal K))
    (v : W.has (ordinal S)) (l : Limit S) (k : K < S)
    (t : T < S) (e : Finds (level K) (ordinal S) (ordinal T))
    (u : W.has g) (p : MapOn (omegaObj D) (level T) g) : Inside S g := by
  obtain ⟨r,d,f⟩ := (finds_level l).mp e
  have y := Scope.lower_level h.first.1
  have a := Scope.lower_level (Scope.down v (ordinal_lt.mpr t))
  have z := scope_within (Scope.lower_level v) l
  obtain ⟨s,m,q,w⟩ := p.lift f u (z d) h.numbers.omega a y
  have q' := h.sequence_below m q (.refl _)
  have o : Inside S (omegaObj D) := ((mem_ordinal _ _).mp h.omega_lt).1.up k.1
  have b : Factors (omegaObj D) (level K) (level T) s r g := fun _ _ _ _ _ _ => w _ _ _
  exact b.closed (W:=.atLimit S l) q f p o (level_lower t) (level_lower k) (q'.up k.1) d

theorem Chain.sealed (h : Working W (r+1) (ordinal K))
    (q : Chain W K (ordinal K) b f) (p : Cofinal K S f)
    (v : W.has (ordinal S)) (l : Limit S) (k : K < S) :
    Sealed W (level S) := by
  intro g u a
  obtain ⟨i,m,t⟩ := q.margin h p u a
  obtain ⟨V,e⟩ := all_ordinals (q.ord _ m)
  have y := q.step _ _ m (h.succ_lt m) (self_adj i)
  obtain ⟨d,r,s⟩ := y.2
  have w := (before_ordinal _ _).mp (trans r (earlier (p.below _ (h.succ_lt m))))
  have z : V < S := ordinal_lt.mp (e.symm ▸ p.below _ m)
  have c : Finds (level K) (ordinal S) (ordinal V) :=
    ⟨d,(before_ordinal _ _).mpr w,e.symm ▸ s⟩
  refine (mem_level _ _).mpr (lift_into h v l k z c u (a.retarget ?_))
  exact fun x y f => (level_order _ _).mpr (e.symm ▸ t x y f)

theorem higher (p : Prepared W (r+1) K) (u : W.has b) (o : Ordinal b) :
    ∃ S, W.has (ordinal S) ∧ High W K (ordinal S) ∧ mem b (ordinal S) := by
  obtain ⟨c,h,e,v₀⟩ : ∃ c, W.has c ∧ Ordinal c ∧
      (c=b ∨ mem b c) ∧ (c=ordinal K ∨ mem (ordinal K) c) := by
    rcases comparable o (ordinal_ord K) with t|t|t
    · exact ⟨_,p.first.1,ordinal_ord K,.inr t,.inl rfl⟩
    · exact ⟨b,u,o,.inl rfl,.inl t⟩
    exact ⟨b,u,o,.inl rfl,.inr t⟩
  obtain ⟨f,q⟩ := chain p p.first.1 (ordinal_ord K) h e
  obtain ⟨S,v,l,d,e⟩ := q.top p.toWorking
  have k : K < S := ordinal_lt.mp (v₀.2.elim (fun a => a ▸ d)
    fun a => (ordinal_ord S).1 _ d _ a)
  have m : mem b (ordinal S) := v₀.1.elim (fun a => a ▸ d) fun a => (ordinal_ord S).1 _ d _ a
  exact ⟨S,v,(high_iff v).mpr ⟨l,k,q.sealed p.toWorking e v l k⟩,m⟩

#print axioms lift_into
#print axioms Chain.sealed
#print axioms higher
end GapStudy.ThreeSort.Local.Obj
