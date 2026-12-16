import GapBridge.RowsAxis

/-!
# Reading the uncompressed suffix from the actual packet

Adapted from OneYTruth/Gap/GOneGridSlots.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open Function Reduct RowRec BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {k : ℕ} {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H k} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section

def addressD (u : Num V) (s : Idx H k) (x : Axis H) :=
  (base H).pair u.val (word s x)

theorem address_small {u : X → Num V} {x : X → Axis H} {s : X → Idx H k}
    (a : Term Γ (fun t => (u t).val)) (b : Point H Γ x) (c : Var H Γ s) :
    GraphOf V Γ (fun t => addressD (u t) (s t) (x t)) :=
  cons_graph H a (push_graph (g:=fun t => pack H k (back (s t))) b
    (pack_graph (k := k) (f := fun t => back (s t)) (fun j => c.digits j.succ.succ)))

variable (D : PacketTower.Data H (k+1) N)

def EntryAt (u : Num V) (s : Idx H k) (x : Axis H) (i : U) :=
  Graph.Entry V D.f (addressD u s x) i

theorem entry_small {u : X → Num V} {x : X → Axis H} {s : X → Idx H k} {i : X → U}
    (a : Term Γ (fun t => (u t).val)) (b : Point H Γ x) (v : Var H Γ s) (c : Term Γ i) :
    Def V Γ (fun t => EntryAt D (u t) (s t) (x t) (i t)) := by
  obtain ⟨r,p⟩ := PacketTower.parts H D.f
  have g := address_small (u := u) a b v
  apply (PacketTower.exists_mem (Term.const r) ((g Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
    (Def.entry (Term.const D.f) (Term.snd _ id) (c.fst id)))).congr
  intro t
  constructor
  · rintro ⟨z,_,e,q⟩
    change addressD (u t) (s t) (x t) = z at e
    subst z
    exact q
  rintro ⟨z,m,h⟩
  exact ⟨_,(p _ m _ _ h).1,rfl,z,m,h⟩

def Found (l : Num V) (s : Idx H k) (i : U) :=
  ∃ u x, GOne.Place l (front s) u x ∧ EntryAt D u s x i

theorem found_small (l : Num V) {s : X → Idx H k} {i : X → U}
    (a : Var H Γ s) (b : Term Γ i) :
    Def V Γ (fun t => Found D l (s t) (i t)) := by
  refine Def.existsNum H ?_
  intro Y Δ π m u c
  refine exAxis ?_
  intro Z Θ ρ r x d
  let v := m.trans r
  exact (GOne.place_small l (u:=u ∘ ρ) (front_var (a.comp v)) (r.term c) d).and
    (entry_small D (u:=u ∘ ρ) (r.term c) d (a.comp v) (v.term b))

theorem unique_at (s : Idx H k) (x : Axis H) (h : number H u < number H N) :
    Graph.UniqueAt V D.f (addressD u s x) :=
  D.grid.2.2.2.2.1 _ ⟨_,_,(base H).pair_spec _ _,.inl h,word_ok s x⟩

theorem entry_lt (p : EntryAt D u s x i) (q : EntryAt D v t y j)
    (r : number H u < number H v ∨ u = v ∧
      GridFormula.Earlier V (k+1) (word s x) (word t y)) : Mem V i j := by
  refine (D.grid.2.2.2.2.2.2 _ _ _ _ ⟨p,q⟩).2.mp
    ⟨_,_,_,_,(base H).pair_spec _ _,(base H).pair_spec _ _,?_⟩
  exact r.imp id (fun h => ⟨congrArg Subtype.val h.1,h.2⟩)

end
#print axioms found_small
#print axioms entry_lt
end OmegaY.PTO.Gap.Thin.ParameterRows
