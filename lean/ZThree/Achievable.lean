import ZThree.Requests

/-!
A finite package of requirements involving the hull and its final
condition. The same condition will work for every input tuple in
the hull and every member of a fixed finite list of requirements.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a μ P : Obj D} {R L : Obj D → Obj D → Prop}
    {X : Type} {τ : Input D X} {J : X → Obj D → Prop}

def Achievable (W : Scope D) (a μ P : Obj D) (H : Obj D → Obj D → Prop) :=
  ∃ R, LocalRelation W R ∧ Request P R ∧
    Demand W a μ (fun t => ∀ p, mem p P → HitIn P R t p → H t p)

theorem Achievable.weaken (r : Achievable W a μ P R)
    (t : ∀ u, W.has u → Sub u a → ∀ p, mem p P → R u p → L u p) :
    Achievable W a μ P L := by
  obtain ⟨F,d,h,k⟩ := r
  exact ⟨F,d,h,k.weaken fun u h m e p v q => t _ h m _ v (e p v q)⟩

theorem Achievable.and (s : Setting W a μ)
    (r : Achievable W a μ P R) (l : Achievable W a μ P L) :
    Achievable W a μ P (fun t p => R t p ∧ L t p) := by
  obtain ⟨F,d,h,k⟩ := r
  obtain ⟨G,e,v,t⟩ := l
  refine ⟨_,fun _ _ _ _ x y => (d x y).and (e x y),h.and v,?_⟩
  exact (k.and s t).weaken fun _ _ _ q p m b => ⟨q.1 p m b.left,q.2 p m b.right⟩

theorem Demand.toGoal {T : Obj D → Prop} (d : Demand W a μ T) (P : Obj D) :
    Achievable W a μ P (fun u _ => T u) := by
  let R := fun _ _ : Obj D => True
  have k : LocalRelation W R := fun _ _ _ _ t _ => (Plain.eq t t).congr fun _ => by simp [R]
  have p : Request P R :=
    ⟨fun _ _ _ _ _ _ => True.intro,fun _ _ h => ⟨_,.refl h,True.intro⟩⟩
  exact ⟨R,k,p,d.weaken fun _ _ _ h _ _ _ => h⟩

theorem Achievable.all_list {I : Type} (s : Setting W a μ)
    (R : I → Obj D → Obj D → Prop) (l : List I)
    (h : ∀ i ∈ l, Achievable W a μ P (R i)) :
    Achievable W a μ P (fun t p => ∀ i ∈ l, R i t p) := by
  induction l with
  | nil => exact ((Demand.trivial s).toGoal P).weaken fun _ _ _ _ _ _ _ w => by cases w
  | cons x xs ih =>
    have w := ih fun _ u => h _ (List.mem_cons_of_mem _ u)
    refine ((h x (.head _)).and s w).weaken ?_
    rintro t _ _ p _ ⟨u,v⟩ i m
    rcases List.mem_cons.mp m with rfl|l
    · exact u
    exact v _ l

def Meets (_a P : Obj D) (τ : Input D X) (J : X → Obj D → Prop) (t p : Obj D) :=
  ∀ x, WithinSet t τ x → ∃ q, mem q t ∧ mem q P ∧ Sub q p ∧ J x q

theorem Track.achieve (s : Setting W a μ) (w : W.has P) (v : Sub P a) (h : Track W a τ)
    (d : Plain W (extra τ) (fun z => J z.1 z.2))
    (keep : ∀ x, WithinSet a τ x → Persistent P (J x))
    (dense : ∀ x, WithinSet a τ x → Dense P (J x)) :
    Achievable W a μ P (Meets a P τ J) := by
  obtain ⟨code,k,r⟩ := h
  obtain ⟨F,l,e⟩ := r J d
  refine ⟨_,settled_test w l,settled_request P F,(Demand.pair s).weaken ?_⟩
  intro t _ f paired p _ hit x m
  have b := m.up f
  have u := e _ b
  have monotone : Persistent P (F (code x)) := by
    intro i h q j n
    exact (u j (v _ n.1)).mpr (keep _ b i h ((u i (v _ h)).mp q) j n)
  have active : Dense P (F (code x)) := by
    intro i h
    obtain ⟨q,l,j⟩ := dense _ b i h
    exact ⟨q,l,(u _ (v _ l.1)).mpr j⟩
  obtain ⟨q,g,c,l,d⟩ := hit _ (k _ paired _ m)
  exact ⟨q,g,c,l,(u _ (v _ c)).mp (d.result c monotone active)⟩

#print axioms Track.achieve
#print axioms Achievable.and
end GapStudy.ThreeSort.Local.Obj
