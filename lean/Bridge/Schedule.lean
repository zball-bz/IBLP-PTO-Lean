/-
Part of the schedule proof adapts OneYTruth/Gap/RowGrid.lean in
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0. See ../LICENSE-WO-PTO-Lean.
Modification: the table gives actual limit times, with no grid
length, product cutoff, start-time equation or exhaustion required.
-/
import Bridge.Product

namespace OmegaY.PTO.Gap.Thin.RowRec.Padded
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open Bare Bare.Reglue GapStudy.Window GridFormula
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {c x f : U} {Γ : Set (X → U)}

structure Schedule (G : Book H c) (k r : ℕ) where
  tick : Index H k r → U
  below : ∀ s, Mem V (tick s) c
  above : ∀ s, Mem V H.height (tick s)
  lim : ∀ s, Endpoint.Limit V (tick s)
  strict : ∀ {s t}, s < t → Mem V (tick s) (tick t)
  room : ∀ s, ∃ j, Mem V j c ∧ Mem V (tick s) j ∧ Endpoint.Limit V j
  small : ∀ {X : Type} {Γ : Set (X → U)} {s : X → Index H k r} {i : X → U},
      Var H Γ s → Term Γ i → Def V Γ (fun x => tick (s x) = i x)

theorem schedule (G : Book H c) (h : GapStudy.Window.Table V (k+2) c G.g H.height x f) (r : ℕ) :
    ∃ L : Schedule G k r, ∀ s, Mem V x (G.L (L.tick s)) := by
  obtain ⟨w,p⟩ := anchors H
  choose t e b g using fun s : Index H k r => h.1 _ (address_word w s)
  have inc {s u : Index H k r} (l : s < u) : Mem V (t s) (t u) :=
    h.2 _ _ _ _ (address_word w s) (address_word w u) (e s) (e u) (address_lt p l)
  refine ⟨⟨t,fun s => (g s).1,fun s => (g s).2.1,fun s => (g s).2.2.1,
    fun l => inc l,?_,?_⟩,?_⟩
  · intro s
    let z := push H s.target (push H (w (s.band.val+1)) (pack H k s.digits))
    have a : GridFormula.Word V (List.replicate (k+2) H.height) z :=
      word_push _ (word_push _ (pack_word _))
    obtain ⟨j,d,_,m,_,l,_⟩ := h.1 z a
    have q : GridFormula.Earlier V (k+2) (address w s) z :=
      prior (.inr ⟨rfl,prior (.inl (p (Nat.lt_succ_self _)))⟩)
    exact ⟨j,m,h.2 _ _ _ _ (address_word w s) a (e s) d q,l⟩
  · intro X Γ s i v u
    have a := address_graph w v
    obtain ⟨z,q⟩ := PacketTower.parts H f
    apply (PacketTower.exists_mem (Term.const z) ((a Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
      (Def.entry (Term.const f) (Term.snd _ id) (u.fst id)))).congr
    intro y
    constructor
    · rintro ⟨m,_,eq,o⟩
      change address w (s y) = m at eq
      subst m
      exact (b (s y) _ o).symm
    intro he
    obtain ⟨v,m,o⟩ := e (s y)
    exact ⟨_,(q _ m _ _ o).1,rfl,v,m,he ▸ o⟩
  · intro s
    obtain ⟨l,v,u,a,m⟩ := (g s).2.2.2
    obtain rfl := G.F.unique a
    exact m

theorem usable (s : Supply H (k+2)) (P : Finset U) (r : ℕ) :
    ∃ c, ∃ G : Book H c, ∃ L : Schedule G k r,
      ∀ t z, z ∈ P → Mem V z (G.L (L.tick t)) := by
  obtain ⟨x,u⟩ := PacketTower.packet_set H P
  obtain ⟨c,g,z,f,p,q,t⟩ := s x
  obtain ⟨G,rfl,_⟩ := book_at H p q
  obtain ⟨L,a⟩ := schedule G t r
  exact ⟨c,G,L,fun y => u _ (G.F.trans H _ (.inl (L.below _))) (a y)⟩

#print axioms schedule
#print axioms usable
end OmegaY.PTO.Gap.Thin.RowRec.Padded
