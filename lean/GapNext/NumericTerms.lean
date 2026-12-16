import GapNext.NumericExpression

/-! Arithmetic graphs compose uniformly. The implementations choose fresh indices outside both finite supports. -/
namespace GapStudy.GapNext.Ceiling.Numeric
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Formula Function
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {D : (N → Prop) → Prop} {σ : ℕ → N} {ζ : ℕ → N → Prop}
  {i j k n x y z : ℕ} {c d : Code}


variable {f g : Value}
abbrev UFn := ∀ {N : Type} {W : ℕ → N → N → Prop}, Raw W → N → N
abbrev Predicate := ∀ {N : Type} {W : ℕ → N → N → Prop}, Raw W → N → N → Prop

theorem in_rel (i x y : ℕ) :
    Expressed (fun {_ W} _ σ => W i (σ x) (σ y)) :=
  ⟨.rel i x y,trivial,fun _ _ _ _ => Iff.rfl⟩

namespace Term

theorem var (i : ℕ) : Term (fun _ σ => σ i) :=
  ⟨⟨i+1,fun _ _ _ h => h i (Nat.lt_succ_self _)⟩,
    fun j => ⟨.eq i j,trivial,fun _ _ _ _ => Iff.rfl⟩⟩

theorem zero : Term (fun R _ => R.zero) :=
  ⟨⟨0,fun _ _ _ _ => rfl⟩,fun i => (in_rel Raw.zeroIndex i i).iff
    (fun R _ => (R.zero_graph _ _).trans eq_comm)⟩

theorem compare (a : Term f) (b : Term g) {P : Predicate}
    (p : ∀ i j : ℕ, Expressed (fun R σ => P R (σ i) (σ j))) :
    Expressed (fun R σ => P R (f R σ) (g R σ)) := by
  obtain ⟨u,x⟩ := a.support
  obtain ⟨v,y⟩ := b.support
  let i := u+v
  let j := i+1
  apply ((((a.graph i).and ((b.graph j).and (p i j))).ex j).ex i).iff
  intro N W R σ
  have eq (k : ℕ) (l : k<u ∨ k<v) (a b : N) : update (update σ i a) j b k=σ k := by
    unfold j i
    rw [update_of_ne (by omega),update_of_ne (by omega)]
  have s (a b : N) : f R (update (update σ i a) j b)=f R σ :=
    x R _ _ fun _ h => eq _ (.inl h) _ _
  have t (a b : N) : g R (update (update σ i a) j b)=g R σ :=
    y R _ _ fun _ h => eq _ (.inr h) _ _
  simp only [s,t,update_self,update_of_ne (show i≠j by unfold j;omega)]
  exact ⟨fun ⟨a,b,u,v,r⟩ => by rwa [u,v],fun p => ⟨_,_,rfl,rfl,p⟩⟩

theorem eq (a : Term f) (b : Term g) : Expressed (fun R σ => f R σ=g R σ) :=
  a.compare b (P:=fun _ x y => x=y) (fun i j => (var i).graph j)

theorem rel (a : Term f) (b : Term g) (i : ℕ) :
    Expressed (fun {_ W} R σ => W i (f R σ) (g R σ)) :=
  a.compare b (P:=fun {_ W} _ x y => W i x y) (in_rel i)

theorem applyFn (a : Term f) {F : UFn}
    (p : ∀ i j : ℕ, Expressed (fun R σ => F R (σ i)=σ j)) :
    Term (fun R σ => F R (f R σ)) := by
  obtain ⟨k,h⟩ := a.support
  exact ⟨⟨k,fun R σ τ l => congrArg (F R) (h R σ τ l)⟩,
    fun j => a.compare (var j) (P:=fun R x y => F R x=y) p⟩

theorem succ (a : Term f) : Term (fun R σ => R.S (f R σ)) :=
  a.applyFn (F:=fun R => R.S) fun i j => (in_rel Raw.succIndex i j).iff
    (fun R _ => (R.succ_graph _ _).trans eq_comm)

theorem left (a : Term f) : Term (fun R σ => R.left (f R σ)) :=
  a.applyFn (F:=fun R => R.left) fun i j => (in_rel Raw.fstIndex i j).iff
    (fun R _ => (R.fst_graph _ _).trans eq_comm)

theorem right (a : Term f) : Term (fun R σ => R.right (f R σ)) :=
  a.applyFn (F:=fun R => R.right) fun i j => (in_rel Raw.sndIndex i j).iff
    (fun R _ => (R.snd_graph _ _).trans eq_comm)

theorem pair (a : Term f) (b : Term g) :
    Term (fun R σ => R.pair (f R σ) (g R σ)) := by
  obtain ⟨k,h⟩ := a.support
  obtain ⟨l,v⟩ := b.support
  refine ⟨⟨k+l,?_⟩,?_⟩
  · intro N W R σ τ p
    rw [h R σ τ (fun i m => p i (by omega)),v R σ τ (fun i m => p i (by omega))]
  intro i
  apply ((a.eq (var i).left).and (b.eq (var i).right)).iff
  intro N W R σ
  exact ⟨fun ⟨u,v⟩ => by rw [u,v,R.pair_unpair],fun e => by rw [←e,R.left_pair,R.right_pair];exact ⟨rfl,rfl⟩⟩

#print axioms pair
end Term
end GapStudy.GapNext.Ceiling.Numeric
