import ZThree.LabInduction

/-! Bounded numerical tables, including rectangular tables, are
internally finite. The finite bound uses the actual pairing
operation of the three-sort model. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {L : M.N → Prop} {f : M.N → Obj D} {n : (digits D t).N}

theorem pair_bound (B : Arith.World) : ∀ i j n : B.N,
    i ≤ n → j ≤ n → B.raw.pair i j ≤ B.raw.pair n n := by
  apply Arith.transfer (P:=fun B => ∀ i j n : B.N,
    i ≤ n → j ≤ n → B.raw.pair i j ≤ B.raw.pair n n)
  · route_form
  intro i j n a b
  refine (le_std _ _).mpr ?_
  rw [pair_std,pair_std]
  have p : Nat.pair i j ≤ Nat.pair n j := by
    rcases ((le_std _ _).mp a).eq_or_lt with rfl|h
    · exact le_rfl
    exact (Nat.pair_lt_pair_left _ h).le
  refine p.trans ?_
  rcases ((le_std _ _).mp b).eq_or_lt with rfl|h
  · exact le_rfl
  exact (Nat.pair_lt_pair_right _ h).le

theorem finite_table (k : Numerical W) (p : W.has g) (q : Writes (natObj D) L f g)
    (l : ∀ i : (A).N, L i → i ≤ n) : FiniteIn W g := by
  let R := fun (i z : Obj D) => ∃ y, before y g ∧ z=pair i y
  have d : Link W R := by
    intro X τ i z h w
    refine exEarlier (Mark.const p) ?_
    intro Y υ π m y a
    exact (m.mark w).pair (m.mark h) a
  refine ⟨_,nat_mem D (n+1),d.covers (Scope.down k.omega (nat_mem _ _)) p ?_ ?_⟩
  · intro z m
    obtain ⟨i,h,rfl⟩ := (q _).mp m
    exact ⟨_,(num_le (D:=D) t i n).mpr (l i h),_,(q.entry h).bounds.2,rfl⟩
  rintro x _ y h z w ⟨b,_,rfl⟩ ⟨c,_,rfl⟩
  obtain ⟨i,_,e⟩ := (q _).mp h
  obtain ⟨j,_,u⟩ := (q _).mp w
  obtain rfl := nat_inj D ((pair_injective e).1.symm.trans (pair_injective u).1)
  exact e.trans u.symm

theorem addr_inj :
    Injective (fun ij : (A).N × (A).N => addr D ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ q
  obtain ⟨m,z⟩ := pair_injective q
  exact Prod.ext (nat_inj D m) (nat_inj D z)

#print axioms addr_inj
#print axioms finite_table

theorem finite_rectangle {L : (A).N × (A).N → Prop} {f : (A).N × (A).N → Obj D}
    (k : Numerical W) (p : W.has g)
    (q : Writes (fun ij => addr D ij.1 ij.2) L f g)
    (l : ∀ ij, L ij → ij.1 ≤ n ∧ ij.2 ≤ n) : FiniteIn W g := by
  let R := fun (x z : Obj D) => ∃ i, Here i ∧ ∃ j, Here j ∧ pack i j x ∧
    ∃ a, before a z ∧ z=pair (pair i j) a
  have r : Link W R := by
    intro X τ x z v w
    refine exMember (Mark.const k.omega) ?_
    intro Y υ π m i t
    refine exMember (Mark.const k.omega) ?_
    intro Z κ ρ u j b
    let c := m.trans u
    refine (pack_def k (u.mark t) b (c.mark v)).and (exEarlier (c.mark w) ?_)
    intro Y' υ' σ h a e
    refine (exEarlier (P:=fun r y => y=pair (i (ρ (σ r))) (j (σ r)) ∧
      z (π (ρ (σ r)))=pair y (a r)) ((c.trans h).mark w) ?_).congr ?_
    · intro T δ η o y s
      exact (s.pair (((u.trans h).trans o).mark t) ((h.trans o).mark b)).and
        ((((c.trans h).trans o).mark w).pair s (o.mark e))
    intro r
    dsimp only [Function.comp_apply]
    exact ⟨fun ⟨y,_,m,l⟩ => m ▸ l,fun e =>
      ⟨_,by rw [e];exact (before_pair _ _).1,rfl,e⟩⟩
  let b := (A).raw.pair n n
  refine ⟨_,nat_mem D (b+1),r.covers (Scope.down k.omega (nat_mem _ _)) p ?_ ?_⟩
  · intro z m
    obtain ⟨⟨i,j⟩,h,rfl⟩ := (q _).mp m
    have a := l _ h
    exact ⟨_,(num_le (D:=D) t _ _).mpr (pair_bound A i j n a.1 a.2),_,
      nat_mem D i,_,nat_mem D j,(pack_eq D i j _).mpr rfl,_,(before_pair _ _).2,rfl⟩
  rintro x v y c z d ⟨i,h,j,e,w,a,_,rfl⟩ ⟨u,m,v',s,f,a',_,rfl⟩
  obtain ⟨i,rfl⟩ := (numbers _).mp h
  obtain ⟨j,rfl⟩ := (numbers _).mp e
  obtain ⟨u,rfl⟩ := (numbers _).mp m
  obtain ⟨v',rfl⟩ := (numbers _).mp s
  obtain ⟨x,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ (nat_mem D (b+1)) _ v)
  have eq : (A).raw.pair i j=(A).raw.pair u v' :=
    ((pack_eq _ _ _ _).mp w).trans ((pack_eq _ _ _ _).mp f).symm
  have eu : i=u := ((A).raw.left_pair i j).symm.trans
    ((congrArg (A).raw.left eq).trans ((A).raw.left_pair _ _))
  have ev : j=v' := ((A).raw.right_pair i j).symm.trans
    ((congrArg (A).raw.right eq).trans ((A).raw.right_pair _ _))
  subst u v'
  have l := (q.read (addr_inj (D:=D) t) (i:=(i,j)) (u:=a) |>.mp c).2
  have h := (q.read (addr_inj (D:=D) t) (i:=(i,j)) (u:=a') |>.mp d).2
  exact congrArg _ (l.symm.trans h)

#print axioms finite_rectangle
end GapStudy.ThreeSort.Local.Obj.Lab
