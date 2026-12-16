import YNext.RawPoints

/-! These are actual 030 arrows. Restriction drops the right
endpoint and a chain of vertical arrows composes to a single
owner change, without any extra function parameter. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
namespace Tag
variable {u v w a b t : Tag r} {x₀ y₀ z₀ : Pos} {g h : Graph}


theorem functional (p : C.Before D) (e : a.owner=C) :
    Functional a.pt (graphOf a.pt (rise C D)) := by
  refine ⟨fun h => h.1,fun h => ⟨_,h,rfl⟩,fun u v => u.2.symm.trans v.2,?_⟩
  rintro x y z w ⟨m,rfl⟩ ⟨n,rfl⟩ l
  obtain ⟨v,b,rfl⟩ := lt_iff.mp n
  have z := owner_le b
  rw [e] at z
  exact mono p z l

theorem limited (l : x₀≤y₀) (F : Pos→Pos) :
    restrict x₀ (graphOf y₀ F)=graphOf x₀ F := by
  funext u v
  exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Pos.ltLe h.1 l,h.2⟩⟩

theorem pass (p : C.Before D) (e : a.owner=C) (l : x₀<a.pt) :
    Pass a.pt x₀ (rise C D x₀) (graphOf a.pt (rise C D)) := by
  refine ⟨functional p e,⟨l,rfl⟩,?_⟩
  rintro u v ⟨m,rfl⟩ _
  rw [limited (Pos.leOfLt m)]
  obtain ⟨j,b,rfl⟩ := lt_iff.mp m
  have z := owner_le b
  rw [e] at z
  exact recorded p z

theorem arrow (p : C.Before D) (e : a.owner=C) (l : x₀<a.pt) :
    Arrow a.pt (rise C D a.pt) x₀ (rise C D x₀) (graphOf a.pt (rise C D)) :=
  (pass p e l).atBound (recorded p (.inr e))

theorem chain (p : C.Before D) (e : a.owner=C)
    (v : Pos.Has y₀ (graphOf a.pt (rise C D))) (E : Cluster r 4) :
    thenG (graphOf a.pt (rise C D)) (graphOf y₀ (rise D E))=graphOf a.pt (rise C E) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,⟨l,rfl⟩,_,rfl⟩
    exact ⟨l,(compose_rise p e l).symm⟩
  rintro ⟨l,rfl⟩
  have t : graphOf a.pt (rise C D) x (rise C D x) := ⟨l,rfl⟩
  exact ⟨_,t,(v.facts.2 t).2,compose_rise p e l⟩

theorem trivial_part (e : u.owner.Before C) (D : Cluster r 4) :
    graphOf u.pt (rise C D)=graphOf u.pt id := by
  funext y z
  by_cases l : y<u.pt
  · obtain ⟨t,q,rfl⟩ := lt_iff.mp l
    have v : t.owner.Before C :=
      (owner_le q).elim (fun a => a.trans e) (fun a => by rw [a];exact e)
    rw [graphOf,graphOf,lift_early v];rfl
  simp [graphOf,l]

theorem map_graph (p : C.Before D) (e : a.owner=C)
    (E : Cluster r 4) :
    image (rise D E) (graphOf a.pt (rise C D))=graphOf a.pt (rise C E) := by
  have fix (t : Pos) (b : t<a.pt) : rise D E t=t := by
    obtain ⟨j,l,rfl⟩ := lt_iff.mp b
    have g := owner_le l
    rw [e] at g
    exact lift_early (g.elim (fun z => z.trans p) (fun z => by rw [z];exact p))
  funext x y
  apply propext
  constructor
  · rintro ⟨s,t,⟨l,rfl⟩,rfl,rfl⟩
    rw [fix _ l]
    exact ⟨l,(compose_rise p e l).symm⟩
  rintro ⟨l,rfl⟩
  exact ⟨_,_,⟨l,rfl⟩,fix _ l,compose_rise p e l⟩
end Tag

#print axioms Tag.arrow
#print axioms Tag.chain
#print axioms Tag.map_graph
end
end YNext.Rates
