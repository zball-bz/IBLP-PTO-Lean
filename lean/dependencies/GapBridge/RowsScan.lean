import GapBridge.RowsClip

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneScan.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}

def pool (n : Num V) (A : Raw (Tests V)) (u : U) : Table H k :=
  fun s x => ∃ g, Mem V g u ∧ Check n A (read A g) s ∧ read A g s x

def Output (n : Num V) (A : Raw (Tests V)) (t : Idx H k) (u z : U) :=
  ∃ s, Good n s ∧ s ≤ t ∧ ∃ x, Code A z s x ∧ clause A (clip n (pool n A u)) s x

theorem clip_small {W : X → Table H k} (n : Num V) (d : Knows H Γ W) :
    Knows H Γ (fun w => clip n (W w)) := by
  intro Y Δ π m s x t e
  exact (good_small n t).and (d π m t e)

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)

include P D

theorem check_small (n : Num V) {W : X → Table H k} {s : X → Idx H k}
    (d : Knows H Γ W) (t : Var H Γ s) :
    Def V Γ (fun w => Check n A (W w) (s w)) := by
  refine allIndex ?_
  intro Y Δ π m i l
  refine (good_small n l).imp ((l.le (t.comp m)).imp (allAxis ?_))
  intro Z Θ ρ e y k
  exact (d _ (m.trans e) (l.comp e) k).iff
    (clause_small P D (clip_small n (d.comp (m.trans e))) (l.comp e) k)

theorem pool_small (n : Num V) {u : X → U} (t : Term Γ u) :
    Knows H Γ (fun w => pool (H:=H) (k:=k) n A (u w)) := by
  intro Y Δ π m s x b e
  have l := Map.fst Δ (id : U → U)
  have d : Knows H (up Δ id) (fun w => read A (k := k+2) (r := 1) w.2) :=
    read_small A (Term.snd _ _)
  exact PacketTower.exists_mem (m.term t)
    ((check_small P D n (W := fun w : Y × U => read A w.2) @d (b.comp l)).and
      (d _ (Map.refl _) (b.comp l) (l.point e)))

theorem output_small (n : Num V) {u z : X → U} {s : X → Idx H k} (b : Var H Γ s)
    (t : Term Γ u) (a : Term Γ z) :
    Def V Γ (fun w => Output n A (s w) (u w) (z w)) := by
  refine exIndex ?_
  intro Y Δ π m y e
  refine (good_small n e).and ((e.le (b.comp m)).and (exAxis ?_))
  intro Z Λ ρ l x f
  let v := m.trans l
  exact (code_small A (v.term a) (e.comp l) f).and
    (clause_small P D (clip_small (H:=H) (Γ:=Λ) (W:= fun z => pool (k:=k) n A (u (π (ρ z)))) n (pool_small P D n (v.term t))) (e.comp l) f)

include h

theorem output_params (n : Num V) :
    ∃ B : Finset U, ∀ (s : Idx H k) (u a b d t : U), Head.Trans V a →
      (∀ z ∈ B, Mem V z a) → Mem V H.height a → Mem V H.omega a → Mem V u a →
      Truth.RowTest V a d t → Levels.Def V (Truth.tests V) b a d t →
      ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ Mem V z a ∧ Output n A s u z := by
  letI := numOrder H
  let Θ := ctx H A (k+2) 1
  have c : Var H Θ (fun x => x.1.1) := by
    refine ⟨Eval.axis (.inl (.inl (.inr (.inr (.inl rfl))))),?_,
      fun i => Eval.axis (.inl (.inr ⟨i,rfl⟩))⟩
    intro j
    have l : Term Θ (fun x => num A x.1.1.band.val) :=
      .inl (.inl (.inr (.inr (.inr rfl))))
    exact (Def.eq l (Term.const (num A j.val))).congr fun _ =>
      ⟨fun e => Fin.ext (h.numerals.injective (Subtype.ext e)),fun e =>
        congrArg (fun i : Fin 1 => num A i.val) e⟩
  have t : Term Θ (fun x => x.1.2) := .inl (.inl (.inr (.inl rfl)))
  have z : Term Θ Prod.snd := .inl (.inl (.inl rfl))
  obtain ⟨B,v⟩ := placement H (output_small P D n c t z)
  exact ⟨B,fun s u _ _ _ _ tr p a b l => v (s,u) _ _ _ _ tr p (available tr a b l)⟩

omit P D in
theorem output_iff {s t : Idx H k} (f : Good n s) (e : s ≤ t) {a g u : U}
    (q : ∀ z, Mem V z g ↔ Mem V z a ∧ Output n A t u z)
    (C : Levels.History.Closed V u) (up : ∀ z, Mem V z u → Mem V z a)
    (tr : Head.Trans V u)
    (w : Mem V H.omega u) (height : Mem V H.height u) (x : Axis H) :
    read A g s x ↔ clause A (clip n (pool n A u)) s x := by
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨_,v,_,_,y,c,d⟩ := (q z).mp m
    obtain ⟨rfl,rfl⟩ := p.unique h c
    exact d
  intro a₀
  obtain ⟨z,m,p⟩ := code_exists u C tr w height A s x
  exact ⟨z,(q z).mpr ⟨up _ m,s,f,e,x,p,a₀⟩,p⟩

#print axioms output_params
#print axioms output_iff
end OmegaY.PTO.Gap.Thin.ParameterRows
