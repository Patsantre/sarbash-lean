import Dogma.EndLawAnswer



set_option autoImplicit false
namespace Dogma.EndConsequences.Reach.Specific
open EndScope

structure Address where
  delivery : Bond
  price : Bond
  deriving Repr, DecidableEq

def ref (x : Line) : Address := ⟨x.part.debt.bond,x.price⟩

structure Appendix where
  laws : List (Address × Scope × Rule) := []
  examined : List (Address × Scope × Channel) := []

def portion {α : Type} (t : Line) (xs : List (Address × Scope × α)) :=
  (xs.filter fun x => x.1 == ref t).map Prod.snd

theorem portion_iff {α : Type} (t : Line) (xs : List (Address × Scope × α)) (z) :
    z ∈ portion t xs ↔ (ref t,z) ∈ xs := by
  simp only [portion,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,v⟩,⟨m,k⟩,rfl⟩
    exact k ▸ m
  exact fun m => ⟨_,⟨m,rfl⟩,rfl⟩

def atLine (d : Record) (a : Appendix) (t : Line) :=
  {d with law:={d.law with
    laws:=d.law.laws ++ portion t a.laws
    examined:=d.law.examined ++ portion t a.examined}}

def query (d : Record) (a : Appendix) (t : Line) := applyTo (atLine d a t) t

theorem unchanged (d t) : query d {} t = applyTo d t := by
  simp [query,atLine,portion]

private theorem appended {α : Type} (u : α) (xs ys : List α) :
    u ∈ xs ++ ys ↔ u ∈ xs ∨ u ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs h => simp [h,or_assoc]

theorem source {d a t z} (ok : query d a t = some z) (k n v) :
    .rule k n ∈ z.report.reasons v ↔ ∃ s,
      ((s,Rule.mk k n v) ∈ d.law.laws ∨ (ref t,s,Rule.mk k n v) ∈ a.laws) ∧
      Applies (file d t) s := by
  rw [ruleSource ok]
  simp only [atLine,appended,portion_iff]
  rfl

theorem question {d a t z} (ok : query d a t = some z) (k) :
    .coverage k ∈ z.report.ask ↔ ¬ ∃ s,
       ((s,k) ∈ d.law.examined ∨ (ref t,s,k) ∈ a.examined) ∧ Applies (file d t) s := by
  rw [(scopeStatus ok k).2]
  simp only [Checked,atLine,appended,portion_iff]
  rfl

def joint (d : Record) (a : Appendix) (t u : Line) : Option (Result × Result) := do
  if t = u then none else
    let j ← query d a t
    let k ← query d a u
    return (j,k)

theorem joint_iff (d a t u z y) : joint d a t u = some (z,y) ↔
    t ≠ u ∧ ReceivedFor (atLine d a t) t z ∧ ReceivedFor (atLine d a u) u y := by
  by_cases h : t = u <;> simp [joint,h,query,bind,Option.bind_eq_some,←apply_iff]

theorem different {d a t u z y} (h : joint d a t u = some (z,y)) :
    ref t ≠ ref u ∧ ∀ p ∈ z.payments, ∀ q ∈ y.payments, p.uid ≠ q.uid := by
  obtain ⟨n,r,s⟩ := (joint_iff ..).mp h
  have v : Listed d t := r.1
  have w : Listed d u := s.1
  constructor
  · intro eq
    exact n (identity w (listed v) (.inl (congrArg (fun x => x.price.key) eq)))
  intro p m q k e
  obtain ⟨mp,_,_,i,_⟩ := (recorded ((apply_iff ..).mpr r) _).mp m
  obtain ⟨mq,_,_,j,_⟩ := (recorded ((apply_iff ..).mpr s) _).mp k
  have same : p = q := Trace.unique_id r.2.2.1.1 mp mq e
  subst q
  exact n (identity w (listed v) (.inl (i.symm.trans j)))

def decideBoth (d : Record) (a : Appendix) (t u : Line) :
    Option (Option Return × Option Return) := do
  let (z,y) ← joint d a t u
  let v ← single t z
  let w ← single u y
  return (v,w)

theorem decideBoth_iff (d a t u x w) : decideBoth d a t u = some (x,w) ↔
    t ≠ u ∧ ∃ z y, Resolved (atLine d a t) t z x ∧ Resolved (atLine d a u) u y w := by
  unfold decideBoth
  simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z,y⟩,h,p,r,q,s,rfl,rfl⟩
    obtain ⟨g,k,m⟩ := (joint_iff ..).mp h
    exact ⟨g,z,y,⟨k,(single_iff ..).mp r⟩,m,(single_iff ..).mp s⟩
  · rintro ⟨g,z,y,⟨k,r⟩,m,s⟩
    exact ⟨(z,y),(joint_iff ..).mpr ⟨g,k,m⟩,x,(single_iff ..).mpr r,
      w,(single_iff ..).mpr s,rfl,rfl⟩

theorem oneFund {d a t u x w} (h : decideBoth d a t u = some (x,some w)) :
    w.sender = u.price.creditor ∧ w.payee = u.price.debtor ∧
    w.amount = total (entries (file d u)) ∧ 0 < w.amount ∧ w.amount ≤ u.price.units := by
  obtain ⟨_,_,_,_,v⟩ := (decideBoth_iff ..).mp h
  obtain ⟨g,k,m,n,p,_⟩ := amount v
  exact ⟨g,k,m,n,p⟩

end Dogma.EndConsequences.Reach.Specific
