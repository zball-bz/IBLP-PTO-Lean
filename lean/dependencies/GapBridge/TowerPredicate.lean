import GapBridge.TowerCap
import GapBridge.UniformModel

/-! Arithmetic predicates used to pull back one induction failure at
each height. The second index permits induction over arbitrary internal
tower heights with a single real as parameter. -/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer Function
open Power
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {B : RelN} {L Q H C J : ℕ} {f : N → N}

theorem closed_row [Nonempty N] (A : Raw W) (m : ModelOf numberTruth W D)
    {Y : N → Prop} (d : D Y) (l s : N) : D (row A Y l s) :=
  m.closed d ((Definable.predicate _ _).subst ((GOneSum.pair_def A).comp
    (DefFn.const _ _ l) ((GOneSum.pair_def A).comp (DefFn.const _ _ s) (DefFn.id _ _))))

theorem closed_cost (A : Raw W) (m : ModelOf numberTruth W D)
    (e : W C = fun x y => f x=y) (n : N)
    {S : N → Prop} (v : D S) (x j : N) :
    D (fun a => ¬ (stepBoard A L Q H f n).Cost S x j a) := by
  let g : Fml := .neg (.ex 3 (.and (.neg (.pred 3)) (.and
    (alt (.eq 3 1) (ternary Q 4 3 1)) (ternary C 3 2 0))))
  let σ := fun i : ℕ => if i=1 then x else if i=2 then j else n
  apply m.closed v
  refine ⟨g,σ,0,fun z => ?_⟩
  simp (disch := decide) only [g,σ,real_alt,ternary_eval A,Fml.Real,update_self,update_of_ne,
    Board.Cost,stepBoard,baseAt,e,if_pos,if_neg]

def cell (l s x : ℕ) : Fml :=
  .ex 7 (.ex 8 (.and (.and (.rel fstIndex 7 s) (.rel sndIndex 7 x))
    (.and (.and (.rel fstIndex 8 l) (.rel sndIndex 8 7)) (.pred 8))))

theorem cell_eval (A : Raw W) (l s x : ℕ) (a : l<7) (b : s<7) (c : x<7)
    (σ : ℕ → N) : (cell l s x).Real W P σ ↔ row A P (σ l) (σ s) (σ x) := by
  simp (disch := omega) only [cell,Fml.Real,A.fst_graph,A.snd_graph,update_self,update_of_ne]
  constructor
  · rintro ⟨v,w,⟨e,d⟩,⟨u,t⟩,h⟩
    unfold row
    rw [e,d,A.pair_unpair,u,t,A.pair_unpair]
    exact h
  exact fun h => ⟨A.pair _ _,A.pair _ (A.pair _ _),
    ⟨(A.left_pair _ _).symm,(A.right_pair _ _).symm⟩,
    ⟨(A.left_pair _ _).symm,(A.right_pair _ _).symm⟩,h⟩

def validAt (L : ℕ) : Fml :=
  all' 1 (arr (all' 2 (arr (all' 3 (arr (ternary L 0 3 2) (cell 1 0 3))) (cell 1 0 2)))
    (all' 2 (cell 1 0 2)))

theorem valid_def (A : Raw W) (L : ℕ) (P : N → Prop) :
    Definable W P (fun s => ∀ l, Board.OnOne (baseAt A L s) (row A P l s)) := by
  refine ⟨validAt L,fun _ => A.zero,0,fun n => ?_⟩
  simp (disch := decide) only [validAt,Board.OnOne,baseAt,real_arr,real_all,cell_eval A,
    ternary_eval A,update_self,update_of_ne]

theorem order_zero (A : Raw W) (tr : Transfer standard W P)
    (l : standard L=block B) (eq : standard J=B) :
    baseAt A L A.zero=W J := by
  let z := arr (.rel zeroIndex 0 0) (iff' (ternary L 0 1 2) (.rel J 1 2))
  have a (σ : ℕ → ℕ) : z.Real standard (fun _ => False) σ := by
    simp (disch := decide) only [z,real_arr,real_iff,ternary_eval standardModel,Fml.Real,
      standardModel.zero_graph,l,eq,show standardModel.pair=Nat.pair from rfl,block,Nat.unpair_pair]
    intro h
    rw [h]; exact Iff.rfl
  funext x y
  apply propext
  let ρ := fun i : ℕ => if i=0 then A.zero else if i=1 then x else y
  have u := tr.truth _ (by simp [z,arr,iff',ternary,Fml.Pure]) a ρ
  rw [real_arr,Fml.Real,A.zero_graph,real_iff,ternary_eval A _ _ _ _ (by decide)
    (by decide) (by decide),Fml.Real] at u
  exact u rfl

theorem order_succ (A : Raw W) (tr : Transfer standard W P)
    (l : standard L=block B) (q : standard Q=nextBlock B) (n : N) :
    baseAt A L (A.S n)=baseAt A Q n := by
  let z := arr (.rel succIndex 0 1) (iff' (ternary L 1 2 3) (ternary Q 0 2 3))
  have a (σ : ℕ → ℕ) : z.Real standard (fun _ => False) σ := by
    simp (disch := decide) only [z,real_arr,real_iff,ternary_eval standardModel,Fml.Real,
      standardModel.succ_graph,l,q,show standardModel.pair=Nat.pair from rfl,block,nextBlock,Nat.unpair_pair]
    intro h
    rw [h];exact Iff.rfl
  funext x y
  apply propext
  let ρ := fun i : ℕ => if i=0 then n else if i=1 then A.S n else if i=2 then x else y
  have u := tr.truth _ (by simp [z,arr,iff',ternary,Fml.Pure]) a ρ
  simp (disch := decide) only [z,real_arr,Fml.Real,A.succ_graph,real_iff,ternary_eval A] at u
  exact u rfl

#print axioms valid_def
#print axioms order_succ
end OmegaY.PTO.Gap.Tower
