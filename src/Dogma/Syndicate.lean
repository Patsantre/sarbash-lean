import Dogma.ActivePayments
import Dogma.NamedRows
import Dogma.ForeignTender
set_option autoImplicit false
namespace Dogma.Plural.Active

def total : List Wire → Nat
  | [] => 0
  | x::xs => x.what.units + total xs

theorem conserved {u : Effect} {v : Priority} {a : FileAt} {ls : List Letter}
    {z : Passive.Book} {xs : List Wire} {out : Passive.Book} (h : Moves u v a ls z xs out) :
    out.due + sum out.credits = z.due + sum z.credits ∧
    sum out.credits + out.excess = sum z.credits + z.excess + total xs := by
  induction h with
  | done => simp [total]
  | step h _ ih =>
    rcases h with ⟨_,_,rfl⟩|⟨_,rfl⟩ <;>
      simp only [total,Passive.credit,sum] at * <;> omega

theorem frozen {u : Effect} {v : Priority} {a : FileAt} {ls : List Letter}
    {z : Passive.Book} {xs : List Wire} {out : Passive.Book}
    (h : Moves u v a ls z xs out) (h0 : z.due = 0) :
    out.due = 0 ∧ out.credits = z.credits := by
  induction h with
  | done => exact ⟨h0,rfl⟩
  | step h _ ih =>
    rcases h with ⟨j,_,_⟩|⟨_,rfl⟩
    · omega
    · exact ih h0

theorem complete {u : Effect} {v : Priority} {a : FileAt} {ls : List Letter}
    {z : Passive.Book} {x : Wire} {xs : List Wire} {out : Passive.Book}
    (h : Moves u v a ls z (x::xs) out)
    (enough : z.due ≤ x.what.units) (proper : effect u x.what.recipient (route v a ls x) = some true) :
    out.due = 0 := by
  cases h with
  | step g rest =>
    apply (frozen rest _).1
    rcases g with ⟨_,_,rfl⟩|⟨w,rfl⟩
    · exact Nat.sub_eq_zero_of_le enough
    · exact w.resolve_right (fun m => by
        have bad := (permission_iff ..).mp m
        rw [proper] at bad
        exact Bool.noConfusion (Option.some.inj bad.2))

inductive Method where | agreedOnly | stakes
  deriving Repr, DecidableEq
inductive Arrangement where
  | absent
  | written (amounts : Table)
  | unknown
  deriving Repr, DecidableEq

def source (v : Method) (stakes : Table) : Arrangement → Option (Option Table)
  | .absent => some (if v == .stakes then some stakes else none)
  | .written xs => some (some xs)
  | .unknown => none

def directed (f : File) (v : Method) (stakes : Table) (terms : Arrangement) : Option (Option Table) := do
  let k ← source v stakes terms
  match k with
  | none => some none
  | some xs => (Named.arrange f.group.holders.ids xs).map some

theorem directed_iff (f v stakes terms ys) :
    directed f v stakes terms = some (some ys) ↔
      ∃ xs, source v stakes terms = some (some xs) ∧ Named.Same f.group.holders.ids xs ys := by
  cases source_v : source v stakes terms with
  | none => simp [directed,source_v]
  | some k =>
    cases k <;> simp [directed,source_v,←Named.arrange_iff]



def distribute (f : File) (p : Person) (z : Passive.Book) (v : Method)
    (stakes : Table) (terms : Arrangement) : Option Table := do
  if !(f.group.holders.member p && z.due == 0 && ShareBack.byPerson p z.credits == f.face) then none else
    let arrangement ← directed f v stakes terms
    let xs ← allocation f .holders arrangement
    return ShareBack.others p xs

theorem distribute_iff (f : File) (p : Person) (z : Passive.Book) (v : Method)
    (stakes : Table) (terms : Arrangement) (ys : Table) :
    distribute f p z v stakes terms = some ys ↔
      (p ∈ f.group.holders.ids ∧ z.due = 0 ∧ ShareBack.byPerson p z.credits = f.face) ∧
        ∃ u xs, directed f v stakes terms = some u ∧ Agrees f .holders u xs ∧
          ShareBack.others p xs = ys := by
  simp only [distribute,←Parties.member_iff,←allocation_iff]
  split
  · next e =>
    constructor
    · intro h; cases h
    · rintro ⟨⟨m,h,d⟩,_⟩; simp [m,h,d] at e
  · next e =>
    simp at e
    obtain ⟨⟨m,h⟩,d⟩ := e
    simp [bind,Option.bind_eq_some,m,h,d]

def settlement (v : Method) (u : Effect) (p : Person) (a : FileAt) (r : Tape) (t : Moment)
    (stakes : Table) (terms : Arrangement) (priority := Priority.all) :=
  if wholeThing a.debt || !Foreign.money a.debt.file.object then none else
    (evaluate u priority a r t).bind (fun z => distribute a.debt.file p z v stakes terms)

theorem settlement_iff (v u p a r t stakes terms ys priority) :
    settlement v u p a r t stakes terms priority = some ys ↔
      wholeThing a.debt = false ∧ (∃ k, a.debt.file.object = .money k) ∧
      ∃ z, evaluate u priority a r t = some z ∧ distribute a.debt.file p z v stakes terms = some ys := by
  rw [←Foreign.money_iff]
  cases d : wholeThing a.debt <;> cases m : Foreign.money a.debt.file.object <;>
    simp [settlement,d,m,Option.bind_eq_some]

theorem count (v : Method) (u : Effect) (p : Person) (a : FileAt) (r : Tape) (t : Moment)
    (stakes : Table) (terms : Arrangement) (ys : Table) (priority : Priority)
    (h : settlement v u p a r t stakes terms priority = some ys) :
    ∃ xs, ShareBack.byPerson p xs + sum ys = a.debt.file.face ∧
      (p,ShareBack.byPerson p xs) ∈ xs ∧
      ∀ q n, (q,n) ∈ ys ↔ (q,n) ∈ xs ∧ q ≠ p := by
  obtain ⟨_,_,z,_,g⟩ := (settlement_iff ..).mp h
  obtain ⟨⟨m,_,_⟩,_,xs,_,k,rfl⟩ := (distribute_iff ..).mp g
  have d : xs.map Prod.fst = a.debt.file.group.holders.ids := k.1.2.1
  refine ⟨xs,(ShareBack.portions ..).trans k.1.2.2,ShareBack.oneEntry _ _ ?_ (d.symm ▸ m),?_⟩
  · rw [d]; exact k.1.1.2.1
  · simp [ShareBack.others,List.mem_filter]

end Dogma.Plural.Active
