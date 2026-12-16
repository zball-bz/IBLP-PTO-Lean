import ZThree.Cut

/-! All comparisons of supplied height names have both polarities
at level one. A proper embedding is recorded together with an
omitted target, rather than checked by universal quantification
over other embeddings. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {B : Alphabet M} {r : ℕ}
  {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
  {A D : Height B} {K L : X → Height B} {p q : X → M.R}
  {u v : X → M.F} {x y : M.R}

structure Visible (Γ : Ctx M X) (K : X → Height B) : Prop where
  carrier : Term Γ.fam (fun z => (K z).carrier)
  rel : Term Γ.fam (fun z => (K z).rel)

theorem Visible.const (A : Height B) : Visible Γ (fun _ => A) :=
  ⟨Term.const _,Term.const _⟩

theorem Visible.comp (a : Visible Γ K) (m : Map Δ Γ π) : Visible Δ (K ∘ π) :=
  ⟨m.fam a.carrier,m.fam a.rel⟩

theorem Visible.has (a : Visible Γ K) (h : Term Γ.real p) :
    Simple Γ (fun x => (K x).has (p x)) := Simple.elem h a.carrier

theorem Visible.lt (a : Visible Γ K) (h : Term Γ.real p) (k : Term Γ.real q) :
    Simple Γ (fun x => (K x).lt (p x) (q x)) := B.edge_def a.rel h k

def Maps (A D : Height B) (F : M.F) :=
  Aligned B A.carrier A.rel D.carrier D.rel F ∧
  ∀ i, A.has i → ∃ j, B.edge F i j

def Miss (D : Height B) (F : M.F) := ∃ j, D.has j ∧ ∀ i, ¬ B.edge F i j

theorem maps_def (a : Visible Γ K) (b : Visible Γ L) (h : Term Γ.fam u) :
    Simple Γ (fun x => Maps (K x) (L x) (u x)) := by
  refine (aligned_def B a.carrier a.rel b.carrier b.rel h).and (allR ?_)
  intro Y Δ π m x s
  refine ((a.comp m).has s).imp (exR ?_)
  intro Z Θ ρ n y t
  exact B.edge_def ((m.trans n).fam h) (n.real s) t

theorem miss_def (a : Visible Γ K) (h : Term Γ.fam u) :
    Simple Γ (fun x => Miss (K x) (u x)) := by
  refine exR ?_
  intro Y Δ π m x s
  refine ((a.comp m).has s).and (allR ?_)
  intro Z Θ ρ n y t
  exact (B.edge_def ((m.trans n).fam h) t (n.real s)).neg

theorem le_iff_maps (A D : Height B) : Le A D ↔ ∃ F, Maps A D F := by
  constructor
  · rintro ⟨R,p,q⟩
    obtain ⟨F,h,e⟩ := coded p
    exact ⟨F,h,by rw [e];exact q⟩
  rintro ⟨F,h,e⟩
  exact ⟨_,(aligned_iff _ _ _).mp h,e⟩

theorem lt_iff_miss (A D : Height B) : Lt A D ↔ ∃ F, Maps A D F ∧ Miss D F := by
  constructor
  · rintro ⟨l,n⟩
    obtain ⟨F,g⟩ := (le_iff_maps _ _).mp l
    have u := ((aligned_iff _ _ _).mp g.1).reverse
    obtain ⟨j,h,e,_⟩ := u.least_gap (fun x => n ⟨_,u,x⟩)
    exact ⟨_,g,j,h,e⟩
  rintro ⟨F,h,j,a,n⟩
  exact initial_gap ((aligned_iff _ _ _).mp h.1) h.2 a n

theorem le_positive (a : Visible Γ K) (b : Visible Γ L) :
    Exist 1 Γ (fun x => Le (K x) (L x)) := by
  simp only [le_iff_maps]
  refine exF ?_
  intro Y Δ π m g t
  exact (maps_def (a.comp m) (b.comp m) t).toDef _ _

theorem lt_positive (a : Visible Γ K) (b : Visible Γ L) :
    Exist 1 Γ (fun x => Lt (K x) (L x)) := by
  simp only [lt_iff_miss]
  refine exF ?_
  intro Y Δ π m g t
  exact ((maps_def (a.comp m) (b.comp m) t).and (miss_def (b.comp m) t)).toDef _ _

theorem le_both (t : LevelCA M (r+1)) (a : Visible Γ K) (b : Visible Γ L) :
    Both 1 Γ (fun x => Le (K x) (L x)) := by
  rintro (_|_)
  · exact le_positive a b
  exact (lt_positive b a).neg.congr fun _ => (not_congr (below_iff t).symm).trans not_not

theorem lt_both (t : LevelCA M (r+1)) (a : Visible Γ K) (b : Visible Γ L) :
    Both 1 Γ (fun x => Lt (K x) (L x)) := by
  rintro (_|_)
  · exact lt_positive a b
  exact (le_positive b a).neg.congr fun _ => below_iff t

theorem eqv_both (t : LevelCA M (r+1)) (a : Visible Γ K) (b : Visible Γ L) :
    Both 1 Γ (fun x => Eqv (K x) (L x)) :=
  fun c => (le_both t a b c).and (le_both t b a c)

theorem ident_cut (A D : Height B) (x : M.R) (h : D.has x) :
    Eqv A (D.cut x) ↔ ∃ F, Maps A D F ∧ ∀ y, D.has y → (D.lt y x ↔ ∃ z, B.edge F z y) := by
  constructor
  · intro p
    obtain ⟨R,a,l⟩ := p.1
    have v := eqv_full a l p
    have c := a.join (cut_inclusion h)
    obtain ⟨F,f,e⟩ := coded c
    refine ⟨F,⟨f,?_⟩,?_⟩
    · intro j d
      obtain ⟨z,s⟩ := l j d
      rw [e]
      exact ⟨z,z,s,(a.typed s).2,rfl⟩
    intro y b
    rw [e]
    constructor
    · intro g
      have u := (D.cut_domain _ _).mpr ⟨b,g⟩
      obtain ⟨j,r⟩ := v y u
      exact ⟨j,y,r,u,rfl⟩
    rintro ⟨_,_,_,d,rfl⟩
    exact ((D.cut_domain _ _).mp d).2
  rintro ⟨F,⟨f,a⟩,d⟩
  have g := (aligned_iff _ _ _).mp f
  have c : Initial A (D.cut x) (B.edge F) := by
    constructor
    · exact g.small
    · intro i j u
      obtain ⟨l,e⟩ := g.typed u
      exact ⟨l,(D.cut_domain _ _).mpr ⟨e,(d _ e).mpr ⟨_,u⟩⟩⟩
    · intro i j u k v t
      obtain ⟨_,l,e⟩ := g.forth u _ v t
      exact ⟨_,(D.cut_order _ _ _).mpr l,e⟩
    intro i j u k v t
    exact g.back u _ ((D.cut_domain _ _).mp v).1 ((D.cut_order _ _ _).mp t)
  refine ⟨⟨_,c,a⟩,_,c.reverse,?_⟩
  intro j w
  obtain ⟨k,l⟩ := (D.cut_domain _ _).mp w
  exact (d j k).mp l

theorem cut_positive (a : Visible Γ K) (b : Visible Γ L) (l : Term Γ.real p) :
    Exist 1 Γ (fun x => (L x).has (p x) ∧ Eqv (K x) ((L x).cut (p x))) := by
  let S := fun x => ∃ F, Maps (K x) (L x) F ∧
    ∀ y, (L x).has y → ((L x).lt y (p x) ↔ ∃ z, B.edge F z y)
  have d : Exist 1 Γ S := by
    refine exF ?_
    intro Y Δ π m f h
    refine Simple.toDef ((maps_def (a.comp m) (b.comp m) h).and (allR ?_)) _ _
    intro Z Θ ρ n y t
    have v := m.trans n
    refine ((b.comp v).has t).imp (((b.comp v).lt t (v.real l)).iff (exR ?_))
    intro U Ξ σ j z k
    exact B.edge_def ((n.trans j).fam h) k (j.real t)
  exact (((b.has l).toDef false 1).and d).congr fun _ =>
    and_congr_right fun h => (ident_cut _ _ _ h).symm

#print axioms le_both
#print axioms lt_both
#print axioms eqv_both
#print axioms cut_positive
end GapStudy.ThreeSort.Local.Height
