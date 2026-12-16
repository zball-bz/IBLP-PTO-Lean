import Bridge.Reflection

/-! Downward implication between single positive windows, with the
restriction of the time graph formed in the same ambient universe.
Additional consequences used in comparing with truncation theories. -/
namespace GapStudy.Window
open OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.BoundedDef OmegaY.PTO.Gap.Thin.PacketTower
open OmegaY.PTO.Gap.Thin.Canonical OmegaY.PTO.Gap.Thin.GridFormula
open OmegaY.PTO.Gap.Thin.RowRec OmegaY.PTO.Gap.Thin.RowRec.Padded
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {p x y z : U} {k m w : ℕ}
noncomputable section

theorem some_level (s : Supply H k) (x : U) :
    ∃ c, ∃ D : Book H c, ∃ i, Mem V i c ∧ Mem V H.height i ∧
      Endpoint.Limit V i ∧ Mem V x (D.L i) := by
  obtain ⟨c,g,z,f,p,q,w⟩ := s x
  obtain ⟨D,rfl,_⟩ := book_at H p q
  obtain ⟨u,e⟩ := word_exists H k
  obtain ⟨i,_,_,m,ma,l,b',r,t,j,a⟩ := w.1 _ e
  obtain rfl := D.F.unique j
  exact ⟨c,D,i,m,ma,l,a⟩

theorem layers (s : Supply H k) :
    Constructible Truth.checks V ∧ LocalHist V ∧ Products V := by
  refine ⟨?_,?_,window_products H s⟩
  · intro x
    obtain ⟨c,D,i,m,_,_,l⟩ := some_level s x
    exact ⟨c,D.g,D.last,by rw [Truth.local_exact];exact D.F.run,
      by rw [D.end_eq];exact D.F.nested H _ _ m (.inr rfl) _ l⟩
  intro x ox
  obtain ⟨c,D,i,m,h,_,l⟩ := some_level s x
  have a := (D.trace i (.inl m) (.inl h) x).mpr ⟨l,ox⟩
  obtain ⟨_,_,y⟩ := D.F.rows _ (.inl (D.F.run.1.1 _ m _ a))
  obtain ⟨_,_,e⟩ := Levels.History.restrict H D.F.run y
  exact ⟨_,_,e⟩

theorem pad_small (H : HeadData V) (f : U) (w : ℕ) :
    HeadClock.Small₂ V (fun z i => Graph.Entry V f (pad H w z) i) := by
  intro X Γ u v a b
  obtain ⟨p,t⟩ := parts H f
  have init : GraphOf V Γ u := fun _ _ π l _ c => Def.eq (l.term a) c
  have q := graph_pad H w init
  apply (exists_mem (Term.const p) ((q Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
    (Def.entry (Term.const f) (Term.snd _ _) (b.fst id)))).congr
  intro x
  constructor
  · rintro ⟨y,_,h,e⟩
    change pad H w (u x) = y at h
    subst y
    exact e
  rintro ⟨y,m,e⟩
  exact ⟨_,(t _ m _ _ e).1,rfl,y,m,e⟩

theorem shrink (s : Supply H m) (l : k ≤ m) : Supply H k := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨d,D,i,y,h,t,_⟩ := some_level s H.height
  have a := D.F.trans H _ (.inl y)
  have c := book_closed D y h t
  have u := (D.room (.inl y) h).2.2
  intro x
  obtain ⟨b,g,z,f,r,q,v⟩ := s x
  obtain ⟨j,e⟩ := graph H (window_products H s) (D.L i) b (R:=fun z u => Graph.Entry V f (pad H w z) u) (pad_small H f w)
  refine ⟨b,g,z,j,r,q,?_,?_⟩
  · intro α o
    obtain ⟨δ,p,single,m⟩ := v.1 _ (legal_pad w o)
    exact ⟨δ,(e _ _).mpr ⟨letters H u a c o,m.1,p⟩,
      fun _ b => single _ ((e _ _).mp b).2.2,m⟩
  intro α β δ γ o p u v' f'
  exact v.2 _ _ _ _ (legal_pad w o) (legal_pad w p)
    ((e _ _).mp u).2.2 ((e _ _).mp v').2.2 (earlier_pad H w f')

theorem weaker (l : k ≤ m) {φ : Formula} (p : ded (single k) φ) : ded (single m) φ := by
  apply Bare.Reglue.transfer (fun _ h => single_first h) (fun _ h => single_first h) _ p
  intro U _ W e
  obtain ⟨M⟩ := (base_iff (V:=W)).mp (fun p b => e p (.inl b))
  rintro _ (b|rfl)
  · exact e _ (.inl b)
  exact (Window.valid _ _).mpr (shrink ((Window.valid M.toHeadData m).mp (e _ (.inr rfl))) l)

end
#print axioms layers
#print axioms shrink
#print axioms weaker
end GapStudy.Window
