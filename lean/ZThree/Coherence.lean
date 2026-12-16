import ZThree.Transport

/-!
The same initial segment, represented by two different height graphs,
has isomorphic membership and intrinsic order. The comparison itself
is coded by an admitted family.
-/
namespace GapStudy.ThreeSort.Local.Program
open Ledger Production Function View
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H K : Height B}
    {R : M.R → M.R → Prop} {p : List Clause} {F G J : M.F}
    {i j x y : M.R} {r : ℕ}

noncomputable section

theorem below_fit (a : Height.Initial H K R) (m : R i j) :
    Fits H K (below H i) (below K j) R := by
  constructor
  · rintro x ⟨d,h⟩
    obtain ⟨y,l,b⟩ := a.forth m _ d h
    exact ⟨y,⟨(a.typed b).2,l⟩,b⟩
  rintro y ⟨d,h⟩
  obtain ⟨x,l,b⟩ := a.back m _ d h
  exact ⟨x,⟨(a.typed b).1,l⟩,b⟩

theorem local_iso (a : Height.Initial H K R) (s : Runs (instruction B p) H F)
    (t : Runs (instruction B p) K G) (d : (comparison p F G a).Solves J)
    (m : R i j) : View.Iso (prior H F i) (prior K G j)
      (unionMap (below H i) (unpack B J)) := by
  let P := fun x => ∀ y, R x y → View.Iso (prior H F x) (prior K G y)
    (unionMap (below H x) (unpack B J))
  have e : Simple (realCtx M) P := by
    refine allR ?_
    intro X Γ π n y b
    have v := n.real (realId M)
    exact (a.small v b).imp (View.iso_def (prior_def H (Term.const F) v)
      (prior_def K (Term.const G) b) (union_def B (below_visible H v) (Term.const J)))
  refine H.wf.simple B.low e ?_ i (a.typed m).1 j m
  intro x h ih y z
  have w : Joined H K (row B F) (row B G) (below H x) (below K y) R (unpack B J) :=
    ⟨Section.before h,Section.before (a.typed z).2,
     sound_sub s.sound (fun _ l => l.1),sound_sub t.sound (fun _ l => l.1),
     a,below_fit a z,fun u v l _ c => row_match a s t d c (ih u l.1 l.2 v c)⟩
  exact w.iso

theorem global_iso (a : Height.Initial H K R) (s : Runs (instruction B p) H F)
    (t : Runs (instruction B p) K G) (d : (comparison p F G a).Solves J)
    {P Q} (g : Section H P) (h : Section K Q) (q : Fits H K P Q R) :
    View.Iso (aggregate P (row B F)) (aggregate Q (row B G)) (unionMap P (unpack B J)) := by
  have w : Joined H K (row B F) (row B G) P Q R (unpack B J) :=
    ⟨g,h,sound_sub s.sound g.inside,sound_sub t.sound h.inside,
      a,q,fun _ _ _ _ l => row_match a s t d l (local_iso a s t d l)⟩
  exact w.iso

theorem record_map (P : M.R → Prop) (l : Unary (M:=M) P) (J : M.F) :
    ∃ V, B.edge V = unionMap P (unpack B J) := by
  have q : Binary (M:=M) (unionMap P (unpack B J)) := by
    intro X Γ x y h k
    exact (union_def B (One.fixed l) (Term.const J)).eval h k
  obtain ⟨u,e⟩ := binary_family B q
  exact ⟨u,funext fun _ => funext fun _ => propext (e _ _)⟩

theorem same_type (c : LevelCA M (r+1))
    (s : Runs (instruction B p) H F) (t : Runs (instruction B p) K G)
    (e : Height.Eqv H K) :
    ∃ V : M.F, View.Iso (total H F) (total K G) (B.edge V) := by
  obtain ⟨R,a,h⟩ := e.1
  have l := Height.eqv_full a h e
  obtain ⟨J,d⟩ := (comparison p F G a).solve c
  have q : Fits H K H.has K.has R :=
    ⟨fun x m => by obtain ⟨y,v⟩ := h x m; exact ⟨y,(a.typed v).2,v⟩,
      fun y m => by obtain ⟨x,v⟩ := l y m; exact ⟨x,(a.typed v).1,v⟩⟩
  obtain ⟨V,v⟩ := record_map (B:=B) _ H.has_def J
  exact ⟨V,by rw [v];exact global_iso a s t d (Section.full _) (Section.full _) q⟩

theorem initial_type (c : LevelCA M (r+1))
    (s : Runs (instruction B p) H F) (t : Runs (instruction B p) K G)
    (hj : K.has j) (e : Height.Eqv H (K.cut j)) :
    ∃ V : M.F, View.Iso (total H F) (prior K G j) (B.edge V) := by
  obtain ⟨R,a,h⟩ := e.1
  have l := Height.eqv_full a h e
  have b := a.join (Height.cut_inclusion hj)
  obtain ⟨J,d⟩ := (comparison p F G b).solve c
  have q : Fits H K H.has (below K j) (fun x z => ∃ y, R x y ∧ (K.cut j).has y ∧ y=z) := by
    constructor
    · intro x m
      obtain ⟨y,v⟩ := h x m
      have p := (a.typed v).2
      exact ⟨y,(K.cut_domain _ _).mp p,y,v,p,rfl⟩
    intro y m
    have u := (K.cut_domain _ _).mpr m
    obtain ⟨x,v⟩ := l _ u
    exact ⟨x,(a.typed v).1,y,v,u,rfl⟩
  obtain ⟨V,v⟩ := record_map (B:=B) _ H.has_def J
  exact ⟨V,by rw [v];exact global_iso b s t d (Section.full _) (Section.before hj) q⟩

end
#print axioms local_iso
#print axioms same_type
#print axioms initial_type
end GapStudy.ThreeSort.Local.Program
