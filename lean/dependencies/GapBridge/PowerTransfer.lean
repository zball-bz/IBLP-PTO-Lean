import GapBridge.PowerRank

/-! The two cap formulas transfer to nonstandard number sorts. Each
application of induction is on an arithmetically definable predicate
with just the original counterexample set as a parameter. -/
namespace OmegaY.PTO.Gap.Power
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Transfer Function Raw
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {P : N → Prop}
  {L Q H C : ℕ} {f : N → N}

def wire (S : Raw W) (L Q H : ℕ) (f : N → N) : Board N :=
  ⟨W L,W Q,fun i y x => W H (S.pair i y) x,fun y j => f (S.pair y j),W lessIndex⟩

def ternary (k x y z : ℕ) : Fml :=
  .ex 10 (.and (.rel fstIndex 10 x) (.and (.rel sndIndex 10 y) (.rel k 10 z)))

theorem ternary_eval (S : Raw W) (k x y z : ℕ) (hx : x < 10) (hy : y < 10)
    (hz : z < 10) (σ : ℕ → N) :
    (ternary k x y z).Real W P σ ↔ W k (S.pair (σ x) (σ y)) (σ z) := by
  simp (disch := omega) only [ternary,Fml.Real,S.fst_graph,S.snd_graph,update_self,update_of_ne]
  constructor
  · rintro ⟨t,u,v,h⟩
    rw [u,v,S.pair_unpair]
    exact h
  exact fun a => ⟨_,(S.left_pair _ _).symm,(S.right_pair _ _).symm,a⟩

def checkGood (H : ℕ) : Fml :=
  all' 1 (arr (.neg (.pred 1)) (.ex 2 (.and (.neg (.pred 2)) (ternary H 0 2 1))))

def checkCost (Q C : ℕ) : Fml :=
  .neg (.ex 3 (.and (.neg (.pred 3)) (.and (alt (.eq 3 1) (.rel Q 3 1)) (ternary C 3 2 0))))

theorem defGood (S : Raw W) (P : N → Prop) :
    Definable W P ((wire S L Q H f).Good P) := by
  refine ⟨checkGood H,fun _ => S.zero,0,fun n => ?_⟩
  simp (disch := decide) only [checkGood,real_all,real_arr,ternary_eval S,Fml.Real,
    update_self,update_of_ne,Board.Good,wire]

theorem defCost (S : Raw W) (e : W C = fun x y => f x = y) (P : N → Prop) (x j : N) :
    Definable W P (fun a => ¬(wire S L Q H f).Cost P x j a) := by
  refine ⟨checkCost Q C,fun i => if i=1 then x else j,0,fun n => ?_⟩
  simp (disch := decide) only [checkCost,real_alt,ternary_eval S,Fml.Real,update_self,update_of_ne,
    Board.Cost,wire,e,if_pos,if_neg]

/- Variable 0 is the optional threshold, 1 the original element,
2 and 3 the two trial elements, 4 the chosen position, 5 and 6 costs. -/
def condAt (Q H : ℕ) (flag : Bool) (i : ℕ) : Fml :=
  .and (.rel Q i 1) (if flag then .neg (ternary H 0 i 1) else .eq 1 1)

def checkCap (L Q H C : ℕ) (flag : Bool) : Fml :=
  arr (.ex 2 (condAt Q H flag 2)) (.ex 4 (.and
    (if flag then .rel L 4 0 else .eq 1 1)
    (all' 2 (all' 3 (arr (alt (.eq 2 1) (condAt Q H flag 2))
      (arr (ternary H 4 3 2) (.and (.rel Q 3 1)
        (arr (condAt Q H flag 3) (.ex 5 (.ex 6 (.and (ternary C 3 4 5)
          (.and (ternary C 2 4 6) (.rel lessIndex 5 6)))))))))))))

theorem pure_cap (L Q H C : ℕ) (flag : Bool) : (checkCap L Q H C flag).Pure := by
  cases flag <;> simp [checkCap,condAt,ternary,all',arr,alt,Fml.Pure]

set_option maxHeartbeats 800000 in
theorem cap_eval (S : Raw W) (e : W C = fun x y => f x = y) (flag : Bool) (σ : ℕ → N) :
    (checkCap L Q H C flag).Real W P σ ↔
    (wire S L Q H f).Cap (if flag then some (σ 0) else none) (σ 1) := by
  cases flag <;>
    simp (disch := decide) only [checkCap,condAt,real_arr,real_all,real_alt,ternary_eval S,
      Fml.Real,update_of_ne,update_self,Board.Cap,Board.low,Board.accept,wire,e,
      Bool.false_eq_true,if_true,if_false] <;>
    simp

theorem lift_cap [Nonempty N] (S : Raw W) (a : Transfer standard W P)
    (f0 : ℕ → ℕ) (cf : standard C = fun x y => f0 x = y)
    (e : W C = fun x y => f x = y)
    (law : ∀ u x, (wire standardModel L Q H f0).Cap u x) :
    ∀ u x, (wire S L Q H f).Cap u x := by
  have tr (v : Bool) (σ : ℕ → N) :=
    (cap_eval (L:=L) (Q:=Q) (H:=H) (P:=P) S e v σ).mp
      (a.truth _ (pure_cap _ _ _ _ _) (fun τ => (cap_eval standardModel cf v τ).mpr (law _ _)) σ)
  intro u x
  cases u with
  | none => exact tr false (fun _ => x)
  | some t => exact tr true (fun i => if i = 0 then t else x)

theorem ti [Nonempty N] {B : ℕ → ℕ → Prop} [IsWellOrder ℕ B]
    (hb : PrimrecRel B) (l : standard L = B) (q : standard Q = cmp B)
    (m : ModelOf numberTruth W D) (a : Induct D (W L)) : Induct D (W Q) := by
  obtain ⟨S,_⟩ := (Sentence.raw_of_truth m).raw
  let tr := m.transfer (fun _ => False)
  obtain ⟨H,high_eq⟩ := tr.pr (high_pr hb)
  let f0 := fun u : ℕ => digit u.unpair.1 u.unpair.2
  have fp : Primrec f0 := digit_pr.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)
  obtain ⟨C,f,cf,e,_⟩ := tr.unary fp
  have real : wire standardModel L Q H f0 = realBoard B := by
    unfold wire realBoard f0
    rw [l,q,high_eq]
    simp only [show standardModel.pair = Nat.pair from rfl,Nat.unpair_pair,standard_less]
  have h := lift_cap (L:=L) (Q:=Q) (H:=H) S tr f0 cf e (by rw [real]; exact cap)
  exact Board.induction _ h a m.ti
    (fun P hp => m.closed hp (defGood S P))
    (fun P hp x j => m.closed hp (defCost S e P x j))

#print axioms ti
end OmegaY.PTO.Gap.Power
