/- Adapted from OneYTruth/Gap/RowReflect.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

import KPLevels.Layers

namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
open Levels.History
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b i j x y z g : U}

open GapStudy.Separation

theorem Val.Append.kp_entry (H : GapStudy.Separation.Core V)
    (s : Val.Append V v x b) (g : Graph.OnDomain V v n) :
    Graph.Entry V b i y ↔ Graph.Entry V v i y ∨ i=n ∧ y=x := by
  obtain ⟨u,_,p,⟨q,m,r⟩,l⟩ := s
  obtain rfl := H.same_length g p
  constructor
  · rintro ⟨t,k,h⟩
    rcases (l _).mp k with k|k
    · exact .inl ⟨t,k,h⟩
    exact .inr (h.injective k)
  rintro (⟨t,k,h⟩|⟨rfl,rfl⟩)
  · exact ⟨t,(l _).mpr (.inl k),h⟩
  exact ⟨q,m,r⟩

namespace Parse

theorem kp_pair (H : GapStudy.Separation.Core V) (x y : U) : ∃z, Graph.Pair V z x y :=
  ⟨_,H.kp.facts.pair_spec x y⟩


theorem kp_node_exists (H : GapStudy.Separation.Core V) (n : U) (k : ℕ) (p : U) :
    ∃ f, Node V f n k p := by
  obtain ⟨c,h⟩ := H.numeral_exists k
  obtain ⟨b,u⟩ := kp_pair H c p
  obtain ⟨f,q⟩ := kp_pair H n b
  exact ⟨f,b,c,q,u,h⟩

theorem kp_well_add (H : GapStudy.Separation.Core V) (h : Tree V d) (l : FiniteOrd V n)
    (k : Shape V d f n p) : Well V f n := by
  obtain ⟨b,e⟩ := H.kp.adjoin d f
  have sub z (m : Mem V z d) := (e _).mpr (.inl m)
  refine ⟨k.arity,b,(e _).mpr (.inr rfl),fun u m => ?_⟩
  rcases (e u).mp m with r|rfl
  · exact (h u r).mono sub
  exact ⟨n,p,l,k.mono sub⟩

theorem kp_well_atom (H : GapStudy.Separation.Core V) (l : FiniteOrd V n)
    (k : Node V f n 0 p ∨ Node V f n 1 p) (q : Graph.Pair V p i j)
    (m : Mem V i n) (r : Mem V j n) : Well V f n := by
  obtain ⟨b,_,emp⟩ := H.least.1.1
  exact kp_well_add H (d := b) (p := p) (fun z w => (emp z w).elim) l
    (.inl ⟨k,i,j,q,m,r⟩)

theorem kp_well_not (H : GapStudy.Separation.Core V) (l : FiniteOrd V n) (k : Node V f n 2 p)
    (q : Well V p n) : Well V f n := by
  obtain ⟨e,d,m,r⟩ := q
  exact kp_well_add H r l (p := p) (.inr (.inl ⟨k,m,e⟩))

theorem kp_well_and (H : GapStudy.Separation.Core V) (l : FiniteOrd V n) (k : Node V f n 3 p)
    (q : Graph.Pair V p x y) (hx : Well V x n) (hy : Well V y n) : Well V f n := by
  obtain ⟨a,s,u,b⟩ := hx
  obtain ⟨c,t,v,g⟩ := hy
  obtain ⟨d,e⟩ := H.kp.merge s t
  have ls (z) (m : Mem V z s) := (e z).mpr (.inl m)
  have rs (z) (m : Mem V z t) := (e z).mpr (.inr m)
  have ok (z) (m : Mem V z d) : Good V d z :=
    ((e z).mp m).elim (fun r => (b _ r).mono ls) (fun r => (g _ r).mono rs)
  exact kp_well_add H ok l (p := p) (.inr (.inr (.inl ⟨k,x,y,q,⟨ls x u,a⟩,rs y v,c⟩)))

theorem kp_well_ex (H : GapStudy.Separation.Core V) (l : FiniteOrd V n) (k : Node V f n 4 p)
    (e : Check.Succ V n b) (q : Well V p b) : Well V f n := by
  obtain ⟨r,d,m,a⟩ := q
  exact kp_well_add H a l (p := p) (.inr (.inr (.inr ⟨k,b,e,m,r⟩)))

end Parse

namespace Truth
theorem kp_eval_iff (H : GapStudy.Separation.Core V) {k : ℕ} (node : Node V f n k p) :
    Eval V a d t f v n ↔ At V a d t p v k := by
  constructor
  · rintro ⟨u,h⟩
    rcases h with ⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩|⟨q,e⟩ <;>
      obtain ⟨_,rfl,rfl⟩ := node.kp_unique H q <;> exact e
  intro h
  refine ⟨p,?_⟩
  match k with
  | 0 => exact .inl ⟨node,h⟩
  | 1 => exact .inr (.inl ⟨node,h⟩)
  | 2 => exact .inr (.inr (.inl ⟨node,h⟩))
  | 3 => exact .inr (.inr (.inr (.inl ⟨node,h⟩)))
  | 4 => exact .inr (.inr (.inr (.inr ⟨node,h⟩)))
  | _+5 => exact False.elim h

theorem kp_represented_eq (H : GapStudy.Separation.Core V) (r : RowTest V a d t) (i j : ℕ) :
    Represents V a d t (.eq i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := kp_pair H (σ i) (σ j)
  obtain ⟨f,s⟩ := kp_node_exists H n 0 p
  have u := kp_well_atom H l (.inl s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,kp_eval_iff H s]
  exact (atom_iff false h g (e i) (e j)).trans Subtype.val_inj

theorem kp_represented_mem (H : GapStudy.Separation.Core V) (r : RowTest V a d t) (i j : ℕ) :
    Represents V a d t (bel i j) := by
  intro n l σ m
  obtain ⟨p,h⟩ := kp_pair H (σ i) (σ j)
  obtain ⟨f,s⟩ := kp_node_exists H n 1 p
  have u := kp_well_atom H l (.inr s) h (m i) (m j)
  refine ⟨f,u,fun v b g ρ e => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,u⟩,kp_eval_iff H s]
  exact atom_iff true h g (e i) (e j)


theorem kp_represented_not (H : GapStudy.Separation.Core V) (r : RowTest V a d t)
    {q : Formula} (h : Represents V a d t q) : Represents V a d t (.neg q) := by
  intro n l σ m
  obtain ⟨p,u,e⟩ := h n l σ m
  obtain ⟨f,s⟩ := kp_node_exists H n 2 p
  have k := kp_well_not H l s u
  refine ⟨f,k,fun v b g ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨b,g,k⟩,kp_eval_iff H s]
  exact not_congr (e v b g ρ a)

theorem kp_represented_and (H : GapStudy.Separation.Core V) (r : RowTest V a d t)
    {q u : Formula} (h : Represents V a d t q) (k : Represents V a d t u) :
    Represents V a d t (.and q u) := by
  intro n l σ m
  obtain ⟨x,z,e⟩ := h n l σ m
  obtain ⟨y,g,b⟩ := k n l σ m
  obtain ⟨p,w⟩ := kp_pair H x y
  obtain ⟨f,s⟩ := kp_node_exists H n 3 p
  have c := kp_well_and H l s w z g
  refine ⟨f,c,fun v p j ρ a => ?_⟩
  rw [r.2.2 _ _ _ ⟨p,j,c⟩,kp_eval_iff H s]
  exact (conj_iff w).trans (and_congr (e v p j ρ a) (b v p j ρ a))

theorem kp_finite_succ (H : GapStudy.Separation.Core V) (l : FiniteOrd V n) :
    ∃ m, Check.Succ V n m ∧ FiniteOrd V m := by
  obtain ⟨m,b,s⟩ := H.least.1.2 _ (l _ H.least.1)
  exact ⟨m,s,fun w h => H.least.2 w h _ b⟩

theorem Match.kp_next (H : GapStudy.Separation.Core V) (i : ℕ) (u : Inside V a)
    {σ : ℕ → U} {ρ : ℕ → Inside V a} (h : Match V a v σ ρ) (g : Graph.OnDomain V v n)
    (step : Val.Append V v u.val b) : Match V a b (update σ i n) (update ρ i u) := by
  intro j
  apply (step.kp_entry H g).mpr
  by_cases e : j = i
  · subst j; simp
  rw [update_of_ne e,update_of_ne e]
  exact .inl (h j)

theorem kp_push_length (H : GapStudy.Separation.Core V) (r : RowTest V a d t)
    (m : Mem V b d) (g : Graph.OnDomain V v n) (s : Check.Succ V n p)
    (h : Val.Append V v x b) : Graph.OnDomain V b p := by
  obtain ⟨k,_,l,_⟩ := (r.1.1 _).mp m
  obtain rfl := H.ext k p fun z => (H.append_length h g l z).trans (s z).symm
  exact l

theorem kp_represented_ex (H : GapStudy.Separation.Core V) (r : RowTest V a d t)
    (i : ℕ) {q : Formula} (h : Represents V a d t q) : Represents V a d t (.ex i q) := by
  intro n l σ m
  obtain ⟨w,c,e⟩ := kp_finite_succ H l
  obtain ⟨p,hp,b⟩ := h w e (update σ i n) (by
    intro j
    apply (c _).mpr
    by_cases u : j = i
    · subst j; simp
    rw [update_of_ne u]
    exact .inl (m _))
  obtain ⟨f,s⟩ := kp_node_exists H n 4 p
  have k := kp_well_ex H l s c hp
  refine ⟨f,k,fun v d0 g ρ a0 => ?_⟩
  rw [r.2.2 _ _ _ ⟨d0,g,k⟩,kp_eval_iff H s]
  change SomeValue V a d t p v ↔ ∃ x, EdgeCode.Sat (inner V a) q (update ρ i x)
  constructor
  · rintro ⟨x,u,y,z,j,u'⟩
    exact ⟨⟨x,y⟩,(b _ z (kp_push_length H r z g c j) _
      (a0.kp_next H i ⟨x,y⟩ g j)).mp u'⟩
  rintro ⟨x,h⟩
  obtain ⟨u,z,j⟩ := r.1.2.2 _ d0 _ x.property
  exact ⟨x.val,u,x.property,z,j,(b _ z (kp_push_length H r z g c j) _
    (a0.kp_next H i x g j)).mpr h⟩

theorem kp_represent (H : GapStudy.Separation.Core V) (r : RowTest V a d t) {q : Formula}
    (m : Matrix false q) : Represents V a d t q := by
  induction m with
  | eq i j => exact kp_represented_eq H r i j
  | mem i j => exact kp_represented_mem H r i j
  | neg _ ih => exact kp_represented_not H r ih
  | both _ _ ih jh => exact kp_represented_and H r ih jh
  | exists' i _ _ ih => exact kp_represented_ex H r i ih
  | bd i j _ _ ih =>
    exact kp_represented_ex H r i (kp_represented_and H r (kp_represented_mem H r i j) ih)

#print axioms kp_represent
end Truth
end OmegaY.PTO.Gap.Thin
