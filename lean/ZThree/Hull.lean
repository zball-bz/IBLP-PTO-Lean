import ZThree.HullStep

/-! A supplied set of generators, closed under represented binary
rules. The resulting hull and its enumeration are actual objects
of the chosen scope. The size bound works for omega and for any
larger pairing-closed index set enumerating omega. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c μ t : Obj D} {R : Obj D → Obj D → Obj D → Prop} {r : ℕ}

structure Reservoir (W : Scope D) (μ : Obj D) : Prop where
  coding : Pairable W μ
  distinct : TwoIndices μ
  numbers : Covers W μ (omegaObj D)

theorem Numerical.reservoir (n : Numerical W) : Reservoir W (omegaObj D) :=
  ⟨n.pairable,omega_indices D,Covers.refl n.omega⟩

theorem Pool.reservoir (p : Pool μ) (v : W.has μ) (h : Sub (omegaObj D) μ) :
    Reservoir W μ := ⟨p.pairable v,p.tags,(Covers.refl v).sub h⟩

theorem SetMap.count_union {f : Obj D → Obj D} (h : SetMap W (omegaObj D) f)
    (s : Schemas W (r+1)) (n : Numerical W) (u : Reservoir W μ)
    (p : ∀ i, Covers W μ (f (natObj D i))) (q : RangeOf f (omegaObj D) b) (v : W.has b) :
    Covers W μ (union b) := by
  have m := h.range_covered q u.coding.1 n.omega v u.numbers
  refine union_cover s u.coding v m ?_
  intro x l
  obtain ⟨y,k,rfl⟩ := (q x).mp l
  obtain ⟨i,rfl⟩ := (numbers _).mp k
  exact p i

theorem Rule.hull (d : Rule W a μ R) (s : Schemas W (r+1))
    (n : Numerical W) (m : Reservoir W μ) (v : W.has a) (u : W.has b)
    (l : Sub b a) (k : Covers W μ b) :
    ∃ c, W.has c ∧ Sub b c ∧ Sub c a ∧ Closed a R c ∧ Covers W μ c := by
  obtain ⟨f,h,e,t⟩ := (expand_operation v d.low).iterate n u s
  have p : ∀ i, Sub (f (natObj D i)) a := by
    refine h.induct (P:=fun x => Sub x a) n (s.rules 0 (by omega))
      ((sub_plain (Mark.id W) (Mark.const v)).grade false 0) (by rw [e];exact l) ?_
    exact fun _ q => expand_sub (t _) q
  have q : ∀ i, Covers W μ (f (natObj D i)) := by
    refine h.induct (P:=Covers W μ) n (s.rules 1 (by omega))
      (covers_grade (Mark.const m.coding.1) (Mark.id W)) (by rw [e];exact k) ?_
    exact fun i w => d.advance s m.coding m.distinct (h.output (nat_mem _ i)) (p i) w (t i)
  obtain ⟨z,w,g⟩ := h.range n.omega
  have a' (i) (x) (l : mem x (f (natObj D i))) : mem x (union z) :=
    (mem_union _ _).mpr ⟨_,(g _).mpr ⟨_,nat_mem _ i,rfl⟩,l⟩
  have b' (x) (m : mem x (union z)) : ∃ i, mem x (f (natObj D i)) := by
    obtain ⟨y,l,e⟩ := (mem_union _ _).mp m
    obtain ⟨j,k,rfl⟩ := (g y).mp l
    obtain ⟨i,rfl⟩ := (numbers _).mp k
    exact ⟨_,e⟩
  refine ⟨_,Scope.union w,fun _ r => a' D.B.zero _ (by rw [e];exact r),?_,?_,
    h.count_union s n m q g w⟩
  · intro x l
    obtain ⟨i,f⟩ := b' x l
    exact p _ _ f
  intro x dx y dy u v o
  obtain ⟨i,xi⟩ := b' x dx
  obtain ⟨j,yj⟩ := b' y dy
  obtain ⟨l,k,il,jl⟩ := h.directed n (fun i => expand_up (t i)) (nat_mem D i) (nat_mem D j)
  obtain ⟨l,rfl⟩ := (numbers _).mp k
  exact a' _ _ ((t _ _).mpr (.inr ⟨v,x,il _ xi,y,jl _ yj,o⟩))

#print axioms Rule.hull
end GapStudy.ThreeSort.Local.Obj
