import KPLevels.PhaseGrid

/-! A complete solver for an elementary phase program in ordinary
KP with the given old head. Both strict lookup and one step of
the program reduce to bounded ambient tests. -/
namespace GapStudy.Phases
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function Reduct Thin Thin.HeadClock BoundedDef
open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)
noncomputable section
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
attribute [local instance] indexOrder
open GapStudy.Separation
open OmegaY.PTO.Gap.Uniform

def lookup (H : HeadData V) (k : ℕ) (g : U) (i : Phase H k) (z : Old V) :=
  Graph.Entry V g (slot H i).val z.val

theorem lookup_def {i : X → Phase H k} {z : X → Old V} {g : X → U}
    (p : TermPhase H Γ i) (q : Term Γ (fun x => (z x).val)) (v : Term Γ g) :
    Def V Γ (fun x => lookup H k (g x) (i x) (z x)) := by
  have t : Def V Γ (fun x => ∃y : Old V, slot H (i x)=y ∧
      Graph.Entry V (g x) y.val (z x).val) := by
    refine HullTriangle.exOld H ?_
    intro Y Δ π m y l
    exact (slot_def (i:=i ∘ π) (y:=y) (p.comp _ m) l).and (Def.entry (m.term v) l (m.term q))
  exact t.congr fun _ => by simp [lookup]

theorem prev_reads {i : X → Phase H k} {g : X → U}
    (p : TermPhase H Γ i) (v : Term Γ g) :
    letI := Canonical.numOrder H
    ReadsPhase H Γ (fun x => prev (lookup H k (g x)) (i x)) := by
  letI := Canonical.numOrder H
  intro Y Δ π m y z t l
  exact (lt_def t (p.comp π m)).and (lookup_def (i:=y) (z:=z) t l (v.comp π m))

variable {F : Phase H k → Old V → (Phase H k → Old V → Prop) → Prop}
def compute (H : HeadData V) (k : ℕ) (F : Phase H k → Old V → (Phase H k → Old V → Prop) → Prop)
    (i y g : U) :=
  letI := Canonical.numOrder H
  ∃p : Phase H k, (slot H p).val=i ∧ ∃x : Old V, x.val=y ∧ F p x (prev (lookup H k g) p)

theorem compute_def (l : StepPhase H F) {i y g : X → U} (a : Term Γ i)
    (b : Term Γ y) (c : Term Γ g) :
    Def V Γ (fun x => compute H k F (i x) (y x) (g x)) := by
  letI := Canonical.numOrder H
  unfold compute
  apply some_phase
  intro Y Δ π h p v
  have m : Map Δ Γ π := h
  refine (slot_mem v (m.term a)).and (HullTriangle.exOld H ?_)
  intro Z Γ' ρ n z t
  have q := v.comp ρ n
  exact (Def.eq t ((m.trans n).term b)).and
    (l (i:=p ∘ ρ) (z:=z) q t (prev_reads q ((m.trans n).term c)))

theorem compute_iff (p : Phase H k) (z : Old V) (g : U) :
    letI := Canonical.numOrder H
    compute H k F (slot H p).val z.val g ↔ F p z (prev (lookup H k g) p) := by
  letI := Canonical.numOrder H
  constructor
  · rintro ⟨q,h,x,u,t⟩
    obtain rfl := slot_inj H k (Subtype.ext h)
    obtain rfl := Subtype.ext u
    exact t
  exact fun h => ⟨_,rfl,_,rfl,h⟩

def Frame.machine (D : Frame H k) (l : StepPhase H F) : Recursor V D.d D.r H.carrier where
  op := compute H k F
  test := fun a b c => compute_def l a b c
  past := by
    letI := Canonical.numOrder H
    intro i x g h m n q
    obtain ⟨p,rfl⟩ := (D.dom _).mp m
    let z : Old V := ⟨x,(H.old _).mpr n⟩
    have t : prev (lookup H k g) p = prev (lookup H k h) p := by
      funext j y
      exact propext (and_congr_right fun e =>
        q _ (D.has j) ((D.cmp j p).mpr e) _ ((H.old _).mp y.property))
    exact (compute_iff (H:=H) p z g).trans (by rw [t];exact (compute_iff (H:=H) p z h).symm)

theorem solve [Nonempty U] (M : KP V) (H : HeadData V) (k : ℕ) : SolvesPhase H k := by
  letI := Canonical.numOrder H
  intro F s
  obtain ⟨D⟩ := frame H M k
  obtain ⟨b,f,t⟩ := D.rank M
  obtain ⟨g,e⟩ := (D.machine (F:=F) s).solve M D.linear t
  refine ⟨lookup H k g,?_,fun i z => (e _ (D.has i) _ ((H.old _).mp z.property)).trans
    (compute_iff (H:=H) i z g)⟩
  intro X Γ π m i z l q
  exact lookup_def (i:=i) (z:=z) l q (.const _)

#print axioms solve
end
end GapStudy.Phases
