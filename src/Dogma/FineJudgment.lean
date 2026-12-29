import Dogma.ForfeitConsensus
import Dogma.LenityFloor
import Dogma.ForfeitTotal



set_option autoImplicit false
namespace Dogma.Forfeit.Court.Bench
open Law.File
open Law.File.Fine
structure Claim where
  page : Page
  docket : Key
  penalty : Key
  filed : Moment
  principal : Bond
  missed : Moment
  original : Nat
  origin : Obligations.Penalty.Origin
  deriving DecidableEq

def subject (c : Claim) (q : Ticket) : Matter :=
  let b := c.page.calendar.debt
  let s := q.title.chosen
  let f := c.page.incident.file.facts
  ⟨c.docket,c.penalty,b.debtor,b.creditor,s.origin,f.businessPerson,f.inBusiness,s.tariff.fine⟩
def sameDemand (c : Claim) (q : Ticket) :=
  c.principal==c.page.calendar.debt && c.missed==c.page.calendar.due &&
    c.penalty != c.principal.key && c.original==(subject c q).amount && c.origin==(subject c q).source
def timed (c : Claim) (e : Proofs) :=
  c.page.asOf==e.heard && c.page.calendar.due.earlier c.filed && c.filed.through e.heard



def record (c : Claim) (e : Proofs) :=
  let active := fun f : Redress.Fault.Finding =>
    if c.page.calendar.due.earlier f.atTime then f else {f with fact:=.unknown}
  {e with
    requests:=e.requests.filter (fun m => c.filed.through m.filed),
    obvious:=active e.obvious, extraordinary:=active e.extraordinary, danger:=active e.danger}

def accepts (v : Reading) (k : Minimum) (c : Claim) (e : Proofs) (r : Row) (n : Nat) :=
  timed c e && (options c.page).any fun q =>
    q.ground==r && sameDemand c q && decideOne c.page q==some (.owed (subject c q).amount) &&
    sameMatter (subject c q) e && accepted v k (subject c q) (record c e) n

def common (v : Reading) (k : Minimum) (c : Claim) (e : Proofs) (n : Nat) :=
  let xs := fileRows c.page
  !xs.isEmpty && xs.all fun r => accepts v k c e r n

def Allowed (v : Reading) (k : Minimum) (c : Claim) (e : Proofs) (r : Row) (n : Nat) :=
  timed c e=true ∧ ∃ q ∈ options c.page, q.ground=r ∧ sameDemand c q=true ∧
    Redress.Fault.liable (Redress.Fault.resolve .business .text c.page.incident.file c.page.asOf)=.yes ∧
    sameMatter (subject c q) e=true ∧ n ∈ orders v k (subject c q) (record c e)

theorem one (v k c e r n) : accepts v k c e r n=true ↔ Allowed v k c e r n := by
  simp only [accepts,Allowed,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,owed,
    result,and_assoc]
  apply and_congr_right
  intro _
  apply exists_congr
  intro q
  constructor
  · rintro ⟨a,b,i,_,d,_,g,h⟩;exact ⟨a,b,i,d,g,(orders_iff ..).mpr h⟩
  · rintro ⟨a,b,i,d,g,h⟩;exact ⟨a,b,i,a,d,rfl,g,(orders_iff ..).mp h⟩

theorem every (v k c e n) : common v k c e n=true ↔ fileRows c.page≠[] ∧
    ∀ r ∈ fileRows c.page, Allowed v k c e r n := by
  simp [common,List.all_eq_true,one]
  intro _;cases fileRows c.page <;> simp [List.isEmpty]

theorem ifCertain (v k c e n) (h : common v k c e n=true) (r)
    (m : r ∈ fileRows c.page) :
    ∃ a, item c.page r=some (.owed a) ∧ n≤a := by
  obtain ⟨_,q,g,j,_,p,_,o⟩ := ((every ..).mp h).2 r m
  obtain ⟨_,_,b,_,t,f⟩ := (offered ..).mp g
  refine ⟨(subject c q).amount,(positive ..).mpr ⟨q,?_,g,p,rfl⟩,?_⟩
  · exact (printed ..).mpr ⟨b,j,j ▸ t,f⟩
  · rcases (orders_iff ..).mp o with w|⟨_,w,_⟩ <;> omega
end Dogma.Forfeit.Court.Bench
