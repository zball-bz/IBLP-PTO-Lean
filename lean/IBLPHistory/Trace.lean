import IBLPHistory.Encoding

/-! The two predecessor walks are bounded by the user-supplied fuel.
This proof does not require termination at a valid nonzero row. -/
namespace GapStudy.History.PR
open IBLP IBLP.WF030
variable {A B : Type} [Primcodable A] [Primcodable B]

theorem atN : Primrec₂ Line.atN :=
  Primrec₂.mk (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (pts.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
theorem count : Primrec Line.count := Primrec.nat_sub.comp (Primrec.list_length.comp pts) period
theorem pivot : Primrec Line.pivot :=
  atN.comp Primrec.id (Primrec.nat_sub.comp count (Primrec.const 1))
theorem center : Primrec Line.center := atN.comp Primrec.id count
theorem minPt : Primrec Line.minPt := atN.comp Primrec.id (Primrec.const 0)
theorem father : Primrec Line.father :=
  atN.comp Primrec.id (Primrec.nat_sub.comp (Primrec.list_length.comp pts) (Primrec.const 2))
theorem paired : Primrec₂ Line.paired :=
  Primrec₂.mk (atN.comp Primrec.fst
    (Primrec.nat_sub.comp (Primrec.list_idxOf.comp Primrec.snd (pts.comp Primrec.fst))
      (period.comp Primrec.fst)))
theorem afterPaired : Primrec₂ Line.afterPaired :=
  Primrec₂.mk (atN.comp Primrec.fst (Primrec.succ.comp
    (Primrec.nat_sub.comp (Primrec.list_idxOf.comp Primrec.snd (pts.comp Primrec.fst))
      (period.comp Primrec.fst))))
theorem line : Primrec₂ IBLP.line :=
  Primrec₂.mk (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const default))
theorem active : Primrec IBLP.active :=
  Primrec.option_getD.comp last (Primrec.const default)
theorem ap {C : A → Line} {n x : A → ℕ}
    (c : Primrec C) (l : Primrec n) (v : Primrec x) :
    Primrec (fun t => (C t).ap (n t) (x t)) :=
  Primrec.ite (Primrec.nat_lt.comp v (minPt.comp c)) v
    (Primrec.ite (Primrec.nat_le.comp (pivot.comp c) v)
      (Primrec.nat_add.comp v (Primrec.nat_sub.comp l (pivot.comp c)))
      (atN.comp c (Primrec.nat_add.comp (Primrec.list_idxOf.comp v (pts.comp c)) (period.comp c))))

/-- One smaller recursive call with arbitrary primitive-recursive state
change. The step operator can use the old state and the returned value. -/
theorem fuel {f : ℕ → A → B} (next : A → A) (first : A → B) (more : A → B → B)
    (p : Primrec next) (q : Primrec first) (u : Primrec₂ more)
    (e₀ : ∀ a, f 0 a = first a)
    (e₁ : ∀ n a, f (n+1) a = more a (f n (next a))) : Primrec₂ f := by
  let calls := fun x : ℕ × A => if x.1 = 0 then [] else [(x.1-1,next x.2)]
  let done_ := fun (x : ℕ × A) (l : List B) =>
    some (if x.1 = 0 then first x.2 else more x.2 (l.head?.getD (first x.2)))
  have c : Primrec calls := Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.const []) (Primrec.list_cons.comp
      ((Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair (p.comp Primrec.snd))
      (Primrec.const []))
  have d : Primrec₂ done_ := Primrec₂.mk (Primrec.option_some.comp (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
    (q.comp (Primrec.snd.comp Primrec.fst)) (u.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.snd)
        (q.comp (Primrec.snd.comp Primrec.fst))))))
  apply Primrec₂.mk
  apply Primrec.nat_omega_rec' _ Primrec.fst c d
  · rintro ⟨_ | n,a⟩ b h
    · simp [calls] at h
    simp only [calls,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,List.mem_singleton] at h
    subst b
    exact Nat.lt_succ_self _
  rintro ⟨_ | n,a⟩
  · change some (first a) = some (f 0 a)
    rw [e₀]
  change some (more a (f n (next a))) = some (f (n+1) a)
  rw [e₁]

private abbrev Walk := Diagram × ℕ × ℕ
private def lower (e : Line → ℕ) (p : Walk) := e (IBLP.line p.1 p.2.2)
private def advance (e : Line → ℕ) (p : Walk) := (p.1,p.2.1,lower e p)

private theorem pred_pr {e : Line → ℕ} (h : Primrec e) : Primrec (lower e) :=
  h.comp (line.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
private theorem next_pr {e : Line → ℕ} (h : Primrec e) : Primrec (advance e) :=
  Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (pred_pr h))

theorem chase_pr : Primrec₂ (fun n (p : Walk) => chase p.1 p.2.1 n p.2.2) := by
  let more := fun (p : Walk) (l : List ℕ) => if p.2.2 ≤ p.2.1 then [] else p.2.2 :: l
  have h : Primrec₂ more := Primrec₂.mk (Primrec.ite
    (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  exact fuel _ _ _ (next_pr pivot) (Primrec.const []) h (fun _ => rfl) (fun _ _ => rfl)

theorem inside_pr : Primrec₂ (fun n (p : Walk) => inside p.1 p.2.1 n p.2.2) := by
  let more := fun (p : Walk) (l : List ℕ) =>
    if lower Line.father p ≤ p.2.1 then [] else lower Line.father p :: l
  have h : Primrec₂ more := Primrec₂.mk (Primrec.ite
    (Primrec.nat_le.comp ((pred_pr father).comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.const [])
    (Primrec.list_cons.comp ((pred_pr father).comp Primrec.fst) Primrec.snd))
  exact fuel _ _ _ (next_pr father) (Primrec.const []) h (fun _ => rfl) (fun _ _ => rfl)

theorem trace_pr {D : A → Diagram} {r : A → Line} {b : A → ℕ}
    (u : Primrec D) (v : Primrec r) (t : Primrec b) :
    Primrec (fun x => trace (D x) (r x) (b x)) :=
  chase_pr.comp t (u.pair ((paired.comp v t).pair t))

theorem gap_pr {D : A → Diagram} {r : A → Line}
    (u : Primrec D) (v : Primrec r) : Primrec (fun x => gap (D x) (r x)) :=
  Primrec.ite ((Primrec.eq.comp (period.comp v) (Primrec.const 1)).or
    (Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) (period.comp v))
      (Primrec.list_length.comp (pts.comp v))))
    (Primrec.const []) (Primrec.list_reverse.comp
      (inside_pr.comp (center.comp v) (u.pair ((pivot.comp v).pair (center.comp v)))))

#print axioms trace_pr
#print axioms gap_pr
end GapStudy.History.PR
