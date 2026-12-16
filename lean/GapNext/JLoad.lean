import GapNext.JTrace

/-! A finite chain of the specified external length becomes an internal model
sequence by successive appends. This only uses old-root edges between strict triples. -/
namespace GapStudy.GapNext.SpineOrder
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Geo OneY.PairPTO.ACA.Geo.Mixed
open GapStudy.GapNext.Spines
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {n m i j : ℕ}
    {K : Ledger M 1 2} {B : Board N 1} {z : N}


def StrictInit (M : Geo.Model N) (B : Board N 1) (n : ℕ) (z : N) :=
  B.mark z ∧ B.width z = Start.numeral M n ∧
    ∀ a x y, B.edge z 0 a x y → a < x

theorem numbered (M : Geo.Model N) : StrictMono (Start.numeral M) :=
  strictMono_nat_of_lt_succ fun _ => M.lt_next _

theorem positions {u : N} (l : u < Start.numeral M n) :
    ∃ i < n, Start.numeral M i=u := by
  induction n with
  | zero => exact ((M.zero u).not_gt l).elim
  | succ n ih =>
    change u < M.S _ at l
    rcases M.cleave l with v|rfl
    · obtain ⟨i,m,e⟩ := ih v
      exact ⟨i,m.trans (Nat.lt_succ_self _),e⟩
    exact ⟨_,Nat.lt_succ_self _,rfl⟩

theorem encode_steps (s : Steps K n) (l : m ≤ n) :
    ∃ w, ∀ i : Fin (n+1), i.val<m → M.atIndex w (Start.numeral M i.val)=s.f i := by
  induction m with
  | zero => exact ⟨0,fun _ h => ((Nat.not_lt_zero _) h).elim⟩
  | succ m ih =>
    obtain ⟨v,t⟩ := ih (by omega)
    obtain ⟨w,u,r⟩ := M.append v (Start.numeral M m) (s.f ⟨m,by omega⟩)
    refine ⟨w,fun i p => ?_⟩
    rcases (Nat.lt_succ_iff.mp p).lt_or_eq with h|h
    · exact (r _ (numbered _ h)).trans (t _ h)
    obtain ⟨i,q⟩ := i
    change i=m at h
    subst i
    exact u

theorem load (s : Steps K n) (u : StrictInit M B n z)
    (t : B.Shape z) : B.Live K z (s.f (Fin.last n)) := by
  obtain ⟨w,e⟩ := encode_steps s le_rfl
  have f (x) (h : x < B.width z) : ∃ i : Fin (n+1), i.val<n ∧ M.atIndex w x=s.f i := by
    rw [u.2.1] at h
    obtain ⟨j,l,rfl⟩ := positions h
    exact ⟨⟨j,l.trans (Nat.lt_succ_self _)⟩,l,e ⟨j,by omega⟩ l⟩
  have g (x y) (l : x < y) (a : y<B.width z) :
      K.L (M.atIndex w x) (M.atIndex w y) := by
    rw [u.2.1] at a
    obtain ⟨j,v,rfl⟩ := positions a
    obtain ⟨i,b,rfl⟩ := positions (l.trans a)
    rw [e ⟨i,by omega⟩ b,e ⟨j,by omega⟩ v]
    exact s.inc _ _ ((numbered _).lt_iff_lt.mp l)
  refine ⟨w,⟨u.1,fun {_ _} a b => g _ _ a b,?_⟩,?_⟩
  · intro i a x y h
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    obtain ⟨_,r,p⟩ := t _ _ _ _ h
    have b := u.2.2 a x y h
    rw [u.2.1] at p
    obtain ⟨j,c,rfl⟩ := positions p
    obtain ⟨l,d,rfl⟩ := positions (r.trans p)
    obtain ⟨i,v,rfl⟩ := positions (b.trans (r.trans p))
    rw [e ⟨i,by omega⟩ v,e ⟨l,by omega⟩ d,e ⟨j,by omega⟩ c]
    exact s.atom _ _ _ ((numbered _).lt_iff_lt.mp b) ((numbered _).lt_iff_lt.mp r)
  intro x v
  obtain ⟨i,h,k⟩ := f _ v
  rw [k]
  exact s.inc _ _ h

#print axioms load
end GapStudy.GapNext.SpineOrder

