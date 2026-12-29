import Dogma.CessionExchange
import Dogma.Knowledge



set_option autoImplicit false
namespace Dogma.Cession.Exchange

structure Review where
  about : Move
  contract : Deal
  ground : Key
  known : Moment
  failure : Evidence

def answer (x : File) (u : Review) (seen : Moment) :=
  if u.about==x.m && u.contract==x.contract && x.m.date.through u.known &&
     u.known.through seen then u.failure else Evidence.unknown

theorem failure_iff (x u seen) : answer x u seen=.yes ↔
    u.about=x.m ∧ u.contract=x.contract ∧ x.m.date.through u.known=true ∧
    u.known.through seen=true ∧ u.failure=.yes := by
  simp [answer,and_assoc]
  split <;> simp_all

def found (x : File) (u : Review) : Warranty.Finding :=
  ⟨x.m.deal,x.m.key,x.m.old,x.m.date.day,u.known.day,.foundational u.ground,true,true,x.m⟩

def paid (x : File) (t : Moment) (ps : Entries) :=
  ((bill x t ps).map Price.paid).getD 0

def request (x : File) (u : Review) (v : Return.Test) (t seen : Moment) (ps : Entries)
    (cs : List Return.Cost) :=
  Return.claim x.m ⟨x.m,.foundational u.ground,[],true,true⟩ v .entire
    (paid x t ps) x.right.b.units x.right.b.units t.day seen.day [found x u] cs

inductive Title where
  | pending
  | conflict
  | acquired (s : Share)
  | invalid (r : Return.Result)
  | invalidBarter
  deriving Repr, DecidableEq

structure Report where
  agreed : Intention
  statementOfPayments : Option Price
  title : Title
  deriving Repr, DecidableEq

def effects (x : File) (u : Review) (v : Return.Test) (t seen : Moment)
    (ps : Entries) (cs : List Return.Cost) : Title :=
  match answer x u seen with
  | .unknown => .pending
  | .conflict => .conflict
  | .no => .acquired (splitAt x.right x.m x.right.b.units)
  | .yes => match x.offer with
    | .barter .. => .invalidBarter
    | _ => .invalid (request x u v t seen ps cs)



def decideFile (x : File) (u : Review) (v : Return.Test) (t seen : Moment)
    (ps : Entries) (cs : List Return.Cost) : Option Report :=
  if valid x t ps && t.through seen then
    some ⟨x.offer,bill x t ps,effects x u v t seen ps cs⟩
  else none

theorem report_iff (x u v t seen ps cs z) :
    decideFile x u v t seen ps cs=some z ↔
    valid x t ps=true ∧ t.through seen=true ∧
    z=⟨x.offer,bill x t ps,effects x u v t seen ps cs⟩ := by
  simp [decideFile,and_assoc]
  intros; exact eq_comm

theorem title_iff (x u v t seen ps cs z s) (h : decideFile x u v t seen ps cs=some z) :
    z.title=.acquired s ↔ answer x u seen=.no ∧ change x.right (proposal x) t true=some s := by
  obtain ⟨a,_,rfl⟩ := (report_iff ..).mp h
  have form := (formed_iff ..).mp (Bool.and_eq_true _ _ |>.mp a).1
  rw [proposal_full x t form]
  cases m : answer x u seen <;> cases o : x.offer <;> simp [effects,m,o]

def cash (x : File) := match x.offer with | .barter .. => false | _ => true

theorem invalid_iff (x u v t seen ps cs z r) (h : decideFile x u v t seen ps cs=some z) :
    z.title=.invalid r ↔ answer x u seen=.yes ∧ cash x=true ∧ request x u v t seen ps cs=r := by
  obtain ⟨_,_,rfl⟩ := (report_iff ..).mp h
  cases m : answer x u seen <;> cases o : x.offer <;> simp [effects,m,o,cash]

theorem priceOnly (x u v t seen ps cs z n d)
    (h : decideFile x u v t seen ps cs=some z) (r : z.title=.invalid (.due n d)) :
    n=paid x t ps ∧ x.m.date.day≤t.day ∧ t.day≤seen.day ∧
    Warranty.Concern.foundational u.ground ∈ Warranty.defects x.m [found x u] t.day seen.day [] true := by
  obtain ⟨_,_,p⟩ := (invalid_iff _ _ _ _ _ _ _ _ _ h).mp r
  obtain ⟨_,_,_,w,j,k,_,_,⟨a,_,b⟩,_⟩ := (Return.due_iff ..).mp p
  have q := (Return.valuation ..).mpr ⟨a,Nat.le_refl _,b⟩
  rw [Return.wholePrice _ _ _ a] at q
  exact ⟨(Option.some.inj q).symm,j,k,w⟩

end Dogma.Cession.Exchange
