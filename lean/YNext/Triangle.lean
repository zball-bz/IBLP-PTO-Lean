import YNext.ClockSolve

/-!
The local constant discipline for the ordinal triangle.
Adapted from OneYTruth/Gap/HullTriangle.lean, lines 126–271,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean.
Only old constants, the carrier, and its height are used.
-/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local.Triangle
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock PairLex
open HullTriangle (mark mark_inj bounded Triangle Measures rank measure_unique measure)
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}

theorem lt_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z < y z) :=
  Def.mem l r

theorem eq_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z = y z) :=
  (Def.eq l r).congr fun _ => mark_inj.eq_iff

theorem le_mark {x y : X → O H} (l : Term H Γ (fun z => mark (x z)))
    (r : Term H Γ (fun z => mark (y z))) : Def H Γ (fun z => x z ≤ y z) :=
  (lt_mark (x:=y) (y:=x) r l).neg.congr fun _ => not_lt

theorem exOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → O H, Term H Δ (fun z => mark (y z)) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst H Γ mark) Prod.snd (Term.snd H _ _)).ex ⟨.height,HullTriangle.bounded H⟩

theorem exOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → Old V, Term H Δ (fun z => (y z).val) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, P x y) :=
  (h Prod.fst (Map.fst H Γ BoundedDef.old) Prod.snd (Term.snd H _ _)).ex (olds H)

theorem allOld (H : HeadData V) {P : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → Old V, Term H Δ (fun z => (y z).val) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst H Γ BoundedDef.old) Prod.snd (Term.snd H _ _)).all (olds H)

theorem allOrd {P : X → O H → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), Map H Δ Γ π →
      ∀ y : Y → O H, Term H Δ (fun z => mark (y z)) → Def H Δ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) :=
  (h Prod.fst (Map.fst H Γ mark) Prod.snd (Term.snd H _ _)).all ⟨.height,HullTriangle.bounded H⟩

theorem pair_old_def {x y z : X → Old V} (p : Term H Γ (fun t => (z t).val))
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Graph.Pair (part V) (z t) (x t) (y t)) :=
  (Local.pair p l r).congr fun _ => (Image.pair_part H _ _ _).symm

theorem entry_old_def {x y z : X → Old V} (p : Term H Γ (fun t => (z t).val))
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Graph.Entry (part V) (z t) (x t) (y t)) :=
  (Def.entry p l r).congr fun _ => (Image.entry_part H _ _ _).symm

theorem mem_old_def {x y : X → Old V}
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => Mem (part V) (x t) (y t)) := Def.mem l r

theorem eq_old_def {x y : X → Old V}
    (l : Term H Γ (fun t => (x t).val)) (r : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => x t = y t) := (Def.eq l r).congr fun _ => Subtype.val_inj

theorem triangle_def {x y : X → O H} {s : X → Old V}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (t : Term H Γ (fun t => (s t).val)) :
    Def H Γ (fun t => Triangle H (x t) (y t) (s t)) := by
  refine allOld H ?_
  intro Z Θ π a z b
  refine (mem_old_def b (a.term t)).iff ?_
  refine exOrd ?_
  intro W Δ ρ c i d
  refine exOrd ?_
  intro M Λ τ g j e
  let k := c.trans g
  let w := a.trans k
  exact (pair_old_def (H := H) (x := obj H ∘ i ∘ τ) (y := obj H ∘ j)
    (k.term b) (g.term d) e).and ((le_mark e (g.term d)).and
      ((lt_mark (g.term d) (w.term l)).or
        ((eq_mark (g.term d) (w.term l)).and (lt_mark e (w.term r)))))

theorem edge_def {s r : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (r t).val)) :
    Def H Γ (fun t => PairLex.Edges (part V) (s t) (r t)) := by
  refine allOld H ?_
  intro Y Δ π a x b
  refine allOld H ?_
  intro W Θ ρ c y d
  let k := a.trans c
  refine (entry_old_def (H := H) (k.term v) (c.term b) d).iff
    ((mem_old_def (c.term b) (k.term u)).and ((mem_old_def d (k.term u)).and ?_))
  let σ := fun i (z : W) => if i = 0 then x (ρ z) else y z
  have obs (i) : Term H Θ (fun z => (σ i z).val) := by
    unfold σ; split_ifs
    · exact c.term b
    exact d
  exact (Def.head H (PairLex.order.small 0 0 1) σ obs).congr fun z =>
    PairLex.order.read _ _ _

theorem value_def {s r x y : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (r t).val))
    (l : Term H Γ (fun t => (x t).val)) (d : Term H Γ (fun t => (y t).val)) :
    Def H Γ (fun t => SetRank.Value (part V) (s t) (r t) (x t) (y t)) := by
  let σ := fun i (z : X) => if i = 6 then s z else if i = 7 then r z else
    if i = 0 then x z else y z
  have obs (i) : Term H Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact u | exact v | exact l | exact d
  exact (Def.head H (SetRank.value_matrix 5) σ obs).congr fun z =>
    SetRank.value_real 5 (by decide)

theorem size_def {s b : X → Old V}
    (u : Term H Γ (fun t => (s t).val)) (v : Term H Γ (fun t => (b t).val)) :
    Def H Γ (fun t => Size (part V) (s t) (b t)) := by
  refine exOld H ?_
  intro Y Δ π a r d
  refine (edge_def (H := H) (a.term u) d).and ?_
  refine allOld H ?_
  intro W Θ ρ c z e
  refine (mem_old_def e ((a.trans c).term v)).iff ?_
  refine exOld H ?_
  intro M Λ τ f x t
  exact value_def (H := H) ((a.trans (c.trans f)).term u) ((c.trans f).term d) t (f.term e)

theorem rank_def {x y z : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t)))
    (w : Term H Γ (fun t => mark (z t))) :
    Def H Γ (fun t => rank (x t) (y t) = z t) := by
  have p : Def H Γ (fun t => Measures H (x t) (y t) (z t)) := by
    refine exOld H ?_
    intro Y Δ π a s t
    exact (triangle_def (a.term l) (a.term r) t).and
      (size_def (H := H) (b := obj H ∘ z ∘ π) t (a.term w))
  exact p.congr fun t => ⟨measure_unique (HullTriangle.measure _ _).choose_spec,
    fun h => h ▸ (show Measures H (x t) (y t) (rank (x t) (y t))
      from (HullTriangle.measure _ _).choose_spec)⟩

theorem next_def {x y : X → O H}
    (l : Term H Γ (fun t => mark (x t))) (r : Term H Γ (fun t => mark (y t))) :
    Def H Γ (fun t => next H (x t) = y t) := by
  let σ := fun i (z : X) => if i = 0 then obj H (x z) else obj H (y z)
  have obs (i) : Term H Γ (fun z => (σ i z).val) := by
    unfold σ; split_ifs <;> first | exact l | exact r
  apply (Def.head H (Pure.succ_matrix 0 1) σ obs).congr
  intro t
  refine (Check.succ_real 0 1).trans ?_
  change Check.Succ (part V) (obj H (x t)) (obj H (y t)) ↔ _
  exact ⟨fun s => obj_inj H (Image.ext H.model fun z => (succ H (x t) z).trans (s z).symm),
    fun q => q ▸ (show Check.Succ (part V) (obj H (x t)) (obj H (next H (x t))) from
      succ H (x t))⟩


#print axioms rank_def
#print axioms next_def
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local.Triangle
