import MixEFacts




set_option autoImplicit false
namespace Revision
open Life Life.Ledger Mixed

structure Awareness where
  notifiedBefore : Option Bool := none
  knewOtherwise : Option Bool := none
  deriving Repr, DecidableEq

structure Evidence where
  facts : E.Facts := ⟨fun _ => none, fun _ _ => none⟩
  awareness : EventId → Option (E.Dated Awareness) := fun _ => none
  select : E.Plan := fun _ _ => none



def regressStatus (refund : Option Bool) (k : Awareness) : E.Status :=
  match refund, k.notifiedBefore, k.knewOtherwise with
  | some false, _, _ | _, some true, _ | _, _, some true => .excluded
  | some true, some false, some false => .supported
  | _, _, _ => .unknown

theorem regress_supported (r : Option Bool) (a : Awareness) :
    regressStatus r a = .supported ↔
      r = some true ∧ a.notifiedBefore = some false ∧ a.knewOtherwise = some false := by
  rcases a with ⟨n,k⟩
  rcases r with _|(_|_) <;> rcases n with _|(_|_) <;> rcases k with _|(_|_) <;> decide

def Evidence.status (d : Evidence) (e : Event) (path : Path) : E.Status :=
  let g := E.onIssue d.facts e
  if path == .repeatRegress then
    let k := E.readAt (.throughRow e.day e.order) (d.awareness e.id)
    regressStatus g.refund (k.getD {})
  else E.status g path





def repeatScope (a : Life.Model.Answer) (l : Line) : Bool :=
  let t := a.book.terms
  match l.event.fact, a.security.contract with
  | .paid payer recipient who n, some contract =>
    let earlier := a.book.entries.filter fun x => before x.event l.event
    let byDebtor := total (fun x => match x.event.fact with
      | .paid p k w _ =>
        if p == who && w == who && k == t.creditor && before contract.issued x.event
        then x.credited else 0
      | _ => 0) earlier
    let priorSurety := total (fun x => match x.flow with
      | .cash .surety .. => x.cash
      | _ => 0) earlier
    let priorRepeat := total (fun x => match x.event.fact with
      | .paid p _ w _ => if p == t.surety && w == who then x.excess else 0
      | _ => 0) earlier
    payer == t.surety && recipient == t.creditor && l.prior == 0 &&
      (earlier.any fun x => match x.event.fact with
        | .paid p k w _ => p == who && k == t.creditor && w == who &&
            x.credited > 0 && x.remaining == 0
        | _ => false) &&
      decide (n + priorRepeat ≤ byDebtor) && decide (n + priorSurety ≤ contract.limit)
  | _, _ => false



def candidate (a : Life.Model.Answer) (id : EventId) (path : Path) :
    Except Gap Claim :=
  if path == .repeatRegress then
    match a.book.lookup id with
    | none => .error .noSource
    | some l => if repeatScope a l then Ledger.review a.book id (some path)
                else .error .outsideScope
  else a.review id path

structure Account where
  chosen : Option Path := none
  paid : Money := 0
  deriving Repr, DecidableEq

inductive Fault where
  | noSource | badOrder | wrongPersons | wrongDebt | wrongMark | duplicateId
  | ineligible (g : Gap) | condition (s : E.Status)
  | incompatible | zero | aboveLimit (available : Money)
  deriving Repr, DecidableEq


def Account.post (b : Account) (p : Path) (amount limit : Money) : Except Fault Account :=
  if amount = 0 then .error .zero
  else if b.chosen.any (fun old => old != p) then .error .incompatible
  else if b.paid + amount > limit then .error (.aboveLimit (limit - b.paid))
  else .ok ⟨some p,b.paid + amount⟩

theorem post_exact {b z : Account} {p : Path} {n bound : Money} :
    b.post p n bound = .ok z ↔
    0 < n ∧ (b.chosen = none ∨ b.chosen = some p) ∧ b.paid + n ≤ bound ∧
      z = ⟨some p,b.paid+n⟩ := by
  have ok : (b.chosen.any (fun old => old != p)) = false ↔
      b.chosen = none ∨ b.chosen = some p := by
    cases b.chosen <;> simp [Option.any]
  rw [← ok]
  unfold Account.post
  split
  · next hn => simp [hn]
  · next hn =>
    split
    · next bad => simp [bad]
    · next good =>
      simp only [Bool.not_eq_true] at good
      split
      · next bad => simp [Nat.not_le.mpr bad]
      · next le => simp [good, Nat.not_lt.mp le, Nat.pos_of_ne_zero hn, eq_comm]

theorem one_route {a b c : Account} {p q : Path} {n m limit : Money}
    (first : a.post p n limit = .ok b) (next : b.post q m limit = .ok c) :
    p = q ∧ a.paid + n + m ≤ limit ∧ c.paid = a.paid + n + m := by
  obtain ⟨_,_,_,rfl⟩ := post_exact.mp first
  obtain ⟨_,h,k,rfl⟩ := post_exact.mp next
  exact ⟨by simpa using h, k, rfl⟩

end Revision
