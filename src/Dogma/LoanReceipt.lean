import Dogma.LoanHistory

set_option autoImplicit false
namespace Dogma.Bilateral.History
open Receipt

structure Documents where
  request : Option Address
  original : Option DebtPaper
  available : Bool
  deriving Repr, DecidableEq



def scene (h : History) (r : AccountAt) (d : Documents) : Scene :=
  ⟨{r.base with units:=r.prior.openAmount},h.payment,true,h.cut,
    d.request.filter (fun a => h.file.issue.time.through a.whenAt),
    d.original.filter (fun p => h.file.issue.time.through p.atTime),d.available,
    {separable:=true,together:=false,inconvenience:=true,provisions:=[]}⟩

def Timely (h : History) (r : AccountAt) (d : Documents) :=
  ∃ a, d.request = some a ∧ h.file.issue.time.through a.whenAt = true ∧
    a.debt = r.base.key ∧ a.event = h.payment.uid ∧ a.sender = r.base.debtor ∧
    a.recipient = r.base.creditor ∧ a.whenAt.through h.payment.time = true

theorem timely_iff (h r d) : (scene h r d).request = true ↔ Timely h r d := by
  rw [request_iff]
  simp only [Asked,scene,Timely]
  cases d.request with
  | none => simp [Option.filter]
  | some a => cases t : h.file.issue.time.through a.whenAt <;> simp [Option.filter,t,and_assoc]

theorem valid (p h r d) (ok : inspect p h = some r) :
    (scene h r d).proper = true := by
  obtain ⟨g,⟨_,z⟩,_,n,_⟩ := (inspect_iff ..).mp ok
  obtain ⟨q,a,_⟩ := z _ (includesLast h)
  have diff := (principal p _ _ _ ((origin_iff ..).mpr g)).2.1
  rw [← direct_iff] at q
  simp only [scene,Scene.proper,Bond.direct] at *
  simp [q,diff,n,a]

theorem feasible (p h r d) (ok : inspect p h = some r) :
    possible (scene h r d) = true := by
  have a := (proper_iff ..).mp (valid p h r d ok)
  rw [possible_iff]
  rcases Nat.eq_or_lt_of_le a.2.2.1 with full|part
  · exact .inl ⟨a.1,full⟩
  · exact .inr ⟨a.1,part,rfl,rfl⟩

structure Checked where
  state : AccountAt
  need : Need
  additional : Option Link
  deriving Repr, DecidableEq



def review (p : Extent) (h : History) (d : Documents) (m : Receipt.Mode) : Option Checked := do
  let r ← inspect p h
  let s := scene h r d
  let n ← due s m
  return ⟨r,n,document r.base h.payment s.request⟩

theorem available (p h d m) :
    (review p h d m).isSome = true ↔ ∃ r, Linked p h r := by
  simp only [review,← inspect_iff]
  cases g : inspect p h with
  | none => simp
  | some a => simp [due,valid p h a d g,feasible p h a d g,show (scene h a d).accepted = true from rfl]

theorem review_iff (p h d m z) :
    review p h d m = some z ↔ Linked p h z.state ∧ Required (scene h z.state d) m z.need ∧
      document z.state.base h.payment (scene h z.state d).request = z.additional := by
  simp only [review,bind,Option.bind_eq_some,pure,Option.pure_def,inspect_iff,due_iff]
  constructor
  · rintro ⟨a,k,n,j,g⟩
    cases g
    exact ⟨k,j,rfl⟩
  · rintro ⟨a,k,n⟩
    exact ⟨z.state,a,z.need,k,by rw [n]⟩

theorem supporting (p h d m z) (ok : review p h d m = some z) :
    z.additional.isSome = true ↔ Timely h z.state d := by
  obtain ⟨k,_,doc⟩ := (review_iff ..).mp ok
  have item := (k.2.1.2 _ (includesLast h)).1
  rw [← doc,receipt_iff,timely_iff]
  exact and_iff_right item



def rolesOf (h : History) (z : Checked) :=
  (⟨z.state.base,.main⟩ : Link) ::
    (document z.state.base h.payment (z.additional.isSome || z.need.original || z.need.lossMark)).toList

theorem simple (p h d m z) (ok : review p h d m = some z) :
    let b := z.state.base
    twoSided b.deal b.debtor b.creditor .performances (rolesOf h z) = false ∧
    (twoSided b.deal b.debtor b.creditor .allDuties (rolesOf h z) = true ↔
      Timely h z.state d ∨ z.need.original=true ∨ z.need.lossMark=true) := by
  obtain ⟨k,_,doc⟩ := (review_iff ..).mp ok
  have diff := (principal p _ _ _ ((origin_iff ..).mpr k.1)).2.1
  have paid := (direct_iff ..).mpr (k.2.1.2 _ (includesLast h)).1
  simp only [rolesOf,← doc,document,paid,← timely_iff]
  cases (scene h z.state d).request <;> cases z.need.original <;> cases z.need.lossMark <;>
    simp [twoSided,existsLink,diff,Ne.symm diff]

def signed (p : Extent) (h : History) (d : Documents) (m : Receipt.Mode) (reply : Reply) : Option Bool := do
  let z ← review p h d m
  return (fulfilled (scene h z.state d) reply).signed

theorem evidence (p h d m reply) :
    signed p h d m reply = some true ↔
    ∃ z, review p h d m = some z ∧ Directed (scene h z.state d) reply.address ∧
      (reply.separate = some h.payment.what.units ∨
       Returned (scene h z.state d) reply ∧
        ∃ a, reply.returned = some a ∧ a.written = some h.payment.what.units) := by
  simp only [signed,bind,Option.bind_eq_some,pure,Option.pure_def,
             Option.some.injEq,signed_iff]
  rfl

end Dogma.Bilateral.History
