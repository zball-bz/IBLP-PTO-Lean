import ZThree.HighChain

/-! Conditions are the actual short binary sequences of the working
scope. Extension is graph inclusion. The carrier is a set and each
condition itself lies below the first uncountable stage. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P a b g h p q x y i : Obj D} {r : ℕ}

theorem Prepared.one (h : Prepared W (r+1) K) : Prepared W 1 K :=
  ⟨⟨h.schemas.one,h.numbers,h.first⟩,h.cover⟩

structure Forcing (W : Scope D) (K : Space D) (P : Obj D) : Prop where
  data : Prepared W 1 K
  carrier : Sequences W K (bits D) P
  small : Sub P (level K)

theorem Prepared.forcing (h : Prepared W (r+1) K) : ∃ P, Forcing W K P := by
  obtain ⟨P,t,q⟩ := h.toWorking.conditions
  exact ⟨P,h.one,t,q⟩

theorem domain_eq (h : MapOn a b g) : domain g=a := by
  refine extensional fun z => (mem_domain _ _).trans ?_
  exact ⟨fun ⟨_,t⟩ => (h.1.read t).1,fun m =>
    by obtain ⟨_,_,r⟩ := h.value m;exact ⟨_,r⟩⟩

theorem domain_sub (e : Sub g h) : Sub (domain g) (domain h) := by
  intro i k
  obtain ⟨z,t⟩ := (mem_domain _ _).mp k
  exact (mem_domain _ _).mpr ⟨z,e _ t⟩

theorem map_sub (d : MapOn a b g) (e : ∀ i y, At g i y → At h i y) : Sub g h := by
  intro z m
  obtain ⟨i,_,y,_,rfl⟩ := d.1 _ m
  exact e _ _ m

noncomputable def bit (D : Basis M) [OrderedBasis D] (s : Bool) :=
  if s then natObj D D.B.one else natObj D D.B.zero

theorem bit_mem (D : Basis M) [OrderedBasis D] (s : Bool) : mem (bit D s) (bits D) := by
  rw [bits,mem_dbl,bit]
  split <;> simp

theorem bit_ne (D : Basis M) [OrderedBasis D] : bit D true ≠ bit D false :=
  fun e => D.B.ar.succ_ne _ (nat_inj D e)

theorem bit_cases (h : mem x (bits D)) : x=bit D false ∨ x=bit D true :=
  (mem_dbl _ _ _).mp h

namespace Forcing
variable (d : Forcing W K P)
include d

theorem has : W.has P := d.carrier.1
theorem inside (p' : mem p P) : Inside K p := (mem_level _ _).mp (d.small _ p')
theorem existsAt (p' : mem p P) :
    W.has p ∧ ∃ i, mem i (ordinal K) ∧ MapOn i (bits D) p := (d.carrier.2 _).mp p'

theorem owned (p' : mem p P) : W.has p := (d.existsAt p').1

theorem mapped (p' : mem p P) : MapOn (domain p) (bits D) p := by
  obtain ⟨_,i,_,h⟩ := d.existsAt p'
  rw [domain_eq h]
  exact h

theorem length (p' : mem p P) : mem (domain p) (ordinal K) := by
  obtain ⟨_,i,m,h⟩ := d.existsAt p'
  rw [domain_eq h]
  exact m

theorem length_ord (p' : mem p P) : Ordinal (domain p) :=
  member_ord (ordinal_ord _) (d.length p')

theorem bits_mem (s : Bool) : W.has (bit D s) :=
  Scope.down (two_values d.data.toWorking).1 (bit_mem D s)

theorem intro (h : W.has p) (t : mem i (ordinal K)) (q : MapOn i (bits D) p) : mem p P :=
  (d.carrier.2 _).mpr ⟨h,_,t,q⟩

theorem empty : mem (natObj D D.B.zero) P := by
  have p := d.data.toWorking.omega_lt
  have m := (ordinal_ord K).1 _ p _ (nat_mem D D.B.zero)
  exact d.intro d.data.numbers.zero m
    ⟨fun _ h => (nat_zero _ h).elim,fun _ h => (nat_zero _ h).elim,fun _ h => (nat_zero _ h).elim⟩

theorem ordinal_arg (u : mem p P) (h : At p i x) : mem i (ordinal K) :=
  (ordinal_ord K).1 _ (d.length u) _ (((d.mapped u).1.read h).1)

theorem smaller (u : mem p P) (l : mem i (domain p)) : mem i (ordinal K) :=
  (ordinal_ord K).1 _ (d.length u) _ l

end Forcing
#print axioms Forcing.empty
#print axioms Prepared.forcing
end GapStudy.ThreeSort.Local.Obj
