import ZThree.RankRec

/-! Independence of the upper ordinal and of all incidental junk
in the coding graphs. We compare complete tables on the common
clock, not by an external transfinite induction over model ordinals.
-/
namespace GapStudy.ThreeSort.Local.Obj.Clock
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G g h b i x p y z v a k c : Obj D} {φ : Query}

theorem clock_inclusion (o : Ordinal z) (r : mem b z ∨ b=z) :
    Sub (Clock b) (Clock z) := by
  intro k m
  obtain ⟨x,j,_,_,rfl⟩ := (mem_product _ _ _).mp m
  obtain ⟨t,l⟩ := mem_clock.mp m
  refine mem_clock.mpr ⟨?_,l⟩
  rcases r with e|rfl
  · exact .inl (t.elim (o.1 _ e _) (fun h => h.symm ▸ e))
  exact t

theorem compare (H : Gauge W K P G) (d : W.has b) (o : Ordinal b)
    (u : W.has g) (w : W.has h)
    (a : Table W K P G φ z g) (c : Table W K P G φ v h)
    (q : Sub (Clock b) (Clock z)) (r : Sub (Clock b) (Clock v)) :
    ∀ i, mem i (Clock b) → ∀ y, At g i y ↔ At h i y := by
  have e := equations H φ d o
  have m : ∀ i, mem i (Clock b) → Agree g h i := by
    refine e.wf.simple e.dom (agree_test u w) ?_
    intro i l ih x _ y _ p t
    have f : Align (Clock b) Earlier i g h := by
      intro j n k a'
      constructor
      · intro s
        obtain ⟨y,_,b⟩ := c.2 j (r j n)
        have v := ih _ n k _ s.bounds.2 _ b.bounds.2 s b
        exact v.symm ▸ b
      intro s
      obtain ⟨y,_,b⟩ := a.2 j (q j n)
      have v := ih _ n k _ b.bounds.2 _ s.bounds.2 b s
      exact v ▸ b
    exact e.single w l (p.right u) (t.right w)
      ((e.localAt u w l (p.right u) f).mp (a.1.read p).2.2) (c.1.read t).2.2
  intro i l y
  constructor
  · intro s
    obtain ⟨x,_,k⟩ := c.2 i (r i l)
    exact (m _ l _ s.bounds.2 _ k.bounds.2 s k).symm ▸ k
  intro s
  obtain ⟨x,_,k⟩ := a.2 i (q i l)
  exact m _ l _ k.bounds.2 _ s.bounds.2 k s ▸ k

theorem coherent (H : Gauge W K P G) (d : W.has b) (o : Ordinal b)
    (u : W.has g) (w : W.has h)
    (a : Table W K P G φ z g) (c : Table W K P G φ v h)
    (s : Ordinal z) (t : Ordinal v) (q : mem b z ∨ b=z) (r : mem b v ∨ b=v)
    (k : Here i) :
    Read g (pair b i) x p ↔ Read h (pair b i) x p :=
  read_congr (compare H d o u w a c (clock_inclusion s q) (clock_inclusion t r) _
    (mem_clock.mpr ⟨.inr rfl,k⟩))

def Gamma (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query) (b i x p : Obj D) :=
  Ordinal b ∧ Here i ∧ ∃ g, W.has g ∧ Table W K P G φ b g ∧ Read g (pair b i) x p

theorem gamma_read (H : Gauge W K P G) (d : W.has b) (o : Ordinal b)
    (u : W.has g) (a : Table W K P G φ z g) (s : Ordinal z)
    (q : mem b z ∨ b=z) (k : Here i) :
    Gamma W K P G φ b i x p ↔ Read g (pair b i) x p := by
  constructor
  · rintro ⟨_,_,h,w,c,t⟩
    exact (coherent H d o u w a c s o q (.inr rfl) k).mpr t
  intro t
  obtain ⟨h,w,c⟩ := table H φ d o
  exact ⟨o,k,h,w,c,(coherent H d o u w a c s o q (.inr rfl) k).mp t⟩

#print axioms coherent
#print axioms gamma_read
end GapStudy.ThreeSort.Local.Obj.Clock
