import Dogma.ReserveDrawing
import Dogma.ForfeitFine




set_option autoImplicit false
namespace Dogma.Reserve.Prospect.Rent
open Forfeit.Law.File (Page Ticket)
open Forfeit.Law.File.Fine (options decideOne)


structure Review where
  terms : Terms
  wire : Wire
  checkedAt : Moment
  rent : Key
  order : Option Order
  damage : Bool

def fresh (a : Review) (p : Page) :=
  let s := a.terms.pact
  (Forfeit.Law.File.debts p).all (fun d => decide (d.deal=s.deal → d.key≠s.debt))

theorem free_iff (a p) : fresh a p=true ↔
    ∀ d ∈ Forfeit.Law.File.debts p, d.deal=a.terms.pact.deal → d.key≠a.terms.pact.debt := by
  simp only [fresh,List.all_eq_true,decide_eq_true_eq]

def same (a : Review) (p : Page) :=
  let d := p.calendar.debt
  let s := a.terms.pact
  fresh a p && a.terms.kind==.penalty && p.asOf==a.checkedAt &&
  d.key==a.rent && d.key != s.debt && d.deal==s.deal && d.basis==.agreement &&
  d.debtor==s.giver && d.creditor==s.holder && d.conduct==.doAct &&
  d.object==.money a.terms.currency && p.papers.coin==a.terms.currency &&
  a.wire.time.earlier p.calendar.due

theorem identity (a p) : same a p=true ↔
    let d := p.calendar.debt
    let s := a.terms.pact
    fresh a p=true ∧ a.terms.kind=.penalty ∧ p.asOf=a.checkedAt ∧ d.key=a.rent ∧ d.key≠s.debt ∧
    d.deal=s.deal ∧ d.basis=.agreement ∧ d.debtor=s.giver ∧ d.creditor=s.holder ∧
    d.conduct=.doAct ∧ d.object=.money a.terms.currency ∧ p.papers.coin=a.terms.currency ∧
    a.wire.time.earlier p.calendar.due=true := by
  simp [same,and_assoc]

def image (a : Review) (n : Nat) :=
  {future a.terms a.wire n a.checkedAt with loss:=a.damage,instruction:=a.order}

def collect (a : Review) (p : Page) (r : Reading) (v : Illustration) (t : Moment) (q : Ticket) := do
  if same a p && p.asOf.through t then
    match ← decideOne p q with
    | .owed n => (balances a.terms (image a n) r v t).map fun z => (n,z)
    | _ => none
  else none
def list (a : Review) (p : Page) (r : Reading) (v : Illustration) (t : Moment) :=
  (options p).filterMap (collect a p r v t)

theorem actual (a p r v t n z) :
    (n,z) ∈ list a p r v t ↔
    same a p=true ∧ p.asOf.through t=true ∧
    (∃ q, decideOne p q=some (.owed n)) ∧
    balances a.terms (image a n) r v t=some z := by
  rw [list,Forfeit.mapped]
  constructor
  · rintro ⟨q,_,h⟩
    simp only [collect,Bool.and_eq_true] at h
    split at h
    · rename_i k
      cases u : decideOne p q with
      | none => simp [u] at h
      | some w =>
        cases w <;> simp [u] at h
        obtain ⟨y,rfl⟩ := h
        exact ⟨k.1,k.2,⟨q,u⟩,y⟩
    · contradiction
  · rintro ⟨k,g,⟨q,vq⟩,l⟩
    exact ⟨q,((Forfeit.Law.File.Fine.owed ..).mp vq).1,by simp [collect,k,g,vq,l]⟩

theorem unused {a p r v t n z} (h : (n,z) ∈ list a p r v t) :
    ∀ d ∈ Forfeit.Law.File.debts p, d.deal=a.terms.pact.deal → d.key≠a.terms.pact.debt :=
  (free_iff ..).mp ((identity ..).mp ((actual ..).mp h).1).1

theorem deadline {a p r v t n z} (h : (n,z) ∈ list a p r v t) :
    p.calendar.due.earlier p.asOf=true ∧
    ∃ i, Redress.Delay.openAt p.calendar i p.calendar.due=true ∧
      Redress.Delay.paused p.calendar i p.calendar.due=false := by
  obtain ⟨_,_,⟨q,k⟩,_⟩ := (actual ..).mp h
  have o := ((Forfeit.Law.File.Fine.owed ..).mp k).1
  have w := ((Forfeit.Law.File.Fine.offered ..).mp o).1
  obtain ⟨_,_,_,_,f,_,g⟩ := Forfeit.Law.File.Fine.period _ w
  exact ⟨f,g⟩
end Dogma.Reserve.Prospect.Rent
