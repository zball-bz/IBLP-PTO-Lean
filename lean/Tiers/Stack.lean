import Bridge.Exact

/-! Any externally finite list of windows can be placed consecutively
over any given set. The clocks are kept separately, and only the last
bounded history is used. No collection over the internal numbers. -/
namespace GapStudy.Window
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.GridFormula
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c g f x y w z i j : U} {d r : ℕ}

abbrev Letter (H : HeadData V) (d : ℕ) (u : U) := Word V (List.replicate d H.height) u

theorem Table.get (t : Table V d c g a x f)
    (p : Word V (List.replicate d a) w) (e : Graph.Entry V f w i) :
    Slot V c g a x i := by
  obtain ⟨_,_,u,h⟩ := t.1 _ p
  exact u i e ▸ h

theorem Table.only (t : Table V d c g a x f)
    (p : Word V (List.replicate d a) w) (e : Graph.Entry V f w i)
    (h : Graph.Entry V f w j) : i = j := by
  obtain ⟨_,_,u,_⟩ := t.1 _ p
  exact (u _ e).trans (u _ h).symm

theorem Table.lift (G : Book H b) (K : Book H c) (h : Mem V b c)
    (t : Table V d b G.g H.height x f) : Table V d c K.g H.height x f := by
  refine ⟨fun w p => ?_,t.2⟩
  obtain ⟨i,e,u,l,o,k,y,v,w,q,m⟩ := t.1 _ p
  have n := K.F.run.1.1 _ h _ l
  have eq := Levels.History.coherent H G.F.run K.F.run (.inl l) (.inl n)
  exact ⟨i,e,u,n,o,k,y,v,w,(eq _ _ _).mp q,m⟩

structure Stack (G : Book H c) (x : U) (d r : ℕ) where
  clock : ℕ → U
  piece : ∀ n, n < r → Table V d c G.g H.height x (clock n)
  across : ∀ {n m}, n < m → m < r → ∀ {w z i j}, Letter H d w → Letter H d z →
    Graph.Entry V (clock n) w i → Graph.Entry V (clock m) z j → Mem V i j

theorem append (h : Supply H d) (G : Book H b) (x : U) :
    ∃ c, ∃ K : Book H c, ∃ f, Mem V b c ∧ Table V d c K.g H.height x f ∧
      ∀ w i, Letter H d w → Graph.Entry V f w i → Mem V b i := by
  obtain ⟨p,u⟩ := (HeadBackground.base H).double x b
  obtain ⟨c,g,z,f,s,q,t⟩ := h p
  obtain ⟨K,rfl,_⟩ := book_at H s q
  have above (w i) (l : Letter H d w) (e : Graph.Entry V f w i) : Mem V b i := by
    obtain ⟨m,a,_,y,v,w,p,h⟩ := t.get l e
    obtain rfl := K.F.unique p
    have mb := K.F.trans H _ (.inl m) _ h _ ((u _).mpr (.inr rfl))
    exact (K.trace _ (.inl m) (.inl a) _).mpr ⟨mb,G.F.run.1⟩
  obtain ⟨w,hw⟩ := PacketTower.word_exists H d
  obtain ⟨i,e,_,m,_⟩ := t.1 _ hw
  refine ⟨c,K,f,K.F.run.1.1 _ m _ (above w i hw e),⟨?_,t.2⟩,above⟩
  intro v a
  obtain ⟨j,q,g,l,y,e,b,r,s,p,t'⟩ := t.1 _ a
  obtain rfl := K.F.unique p
  exact ⟨j,q,g,l,y,e,_,r,s,p,K.F.trans H _ (.inl l) _ t' _ ((u _).mpr (.inl rfl))⟩

theorem multi (h : Supply H d) (x : U) (r : ℕ) :
    ∃ c, ∃ G : Book H c, Nonempty (Stack G x d r) := by
  induction r with
  | zero =>
    obtain ⟨c,G,_⟩ := some_level h x
    exact ⟨c,G,⟨fun _ => x,fun _ l => by omega,fun _ l => by omega⟩⟩
  | succ r ih =>
    obtain ⟨b,G,⟨S⟩⟩ := ih
    obtain ⟨c,K,f,u,t,v⟩ := append h G x
    let w := fun n => if n < r then S.clock n else f
    refine ⟨c,K,⟨w,?_,?_⟩⟩
    · intro n l
      by_cases e : n < r
      · exact (show w n = S.clock n from if_pos e).symm ▸ (S.piece n e).lift G K u
      exact (show w n = f from if_neg e).symm ▸ t
    intro n m a l y z i j p q o k
    have low : n < r := by omega
    rw [show w n = S.clock n from if_pos low] at o
    by_cases e : m < r
    · rw [show w m = S.clock m from if_pos e] at k
      exact S.across a e p q o k
    rw [show w m = f from if_neg e] at k
    exact K.F.run.1.2 _ (t.get q k).1 _ (v _ _ q k) _ ((S.piece n low).get p o).1

#print axioms multi
end GapStudy.Window
