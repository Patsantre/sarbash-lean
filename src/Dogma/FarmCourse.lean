import Dogma.FarmMandate
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.Farm.Mandate
open Choice (shares opened seen)

structure AccountBook where
  entries : List Use
  unpaid : Left
  deriving Repr, DecidableEq

def add (r : Use) (b : AccountBook) := AccountBook.mk (r::b.entries) b.unpaid

def plans (a : Letter) (d : Left) : List Cash → List AccountBook
  | [] => [⟨[],d⟩]
  | e::es => (options a d e).bind fun r => (plans a (reduce d r) es).map (add r)

inductive Course (a : Letter) : Left → List Cash → AccountBook → Prop
  | stop (d : Left) : Course a d [] ⟨[],d⟩
  | paid {d e es r z} (h : Applied a d e r) (k : Course a (reduce d r) es z) :
      Course a d (e::es) (add r z)

theorem whole (a d es b) : b ∈ plans a d es ↔ Course a d es b := by
  induction es generalizing d b with
  | nil =>
    simp [plans]
    constructor
    · rintro rfl;exact .stop _
    · intro h;cases h;rfl
  | cons e es ih =>
    simp only [plans,Joint.collect,List.mem_map,options_iff,ih]
    constructor
    · rintro ⟨r,h,z,k,rfl⟩;exact .paid h k
    · intro g
      cases g with
      | paid h k => exact ⟨_,h,_,k,rfl⟩

theorem existsBook (a d es) : ∃ b, b ∈ plans a d es := by
  induction es generalizing d with
  | nil => exact ⟨_,(whole ..).mpr (.stop _)⟩
  | cons e es ih =>
    obtain ⟨r,h⟩ := possible a d e
    obtain ⟨z,k⟩ := ih (reduce d r)
    exact ⟨_,(whole ..).mpr (.paid ((options_iff ..).mp h) ((whole ..).mp k))⟩

def spent (f : Use → Nat) : List Use → Nat
  | [] => 0
  | r::rs => f r + spent f rs
def transferred : List Cash → Nat
  | [] => 0
  | e::es => e.what.units + transferred es

theorem conserved (a d es b) (w : Course a d es b) :
    b.entries.map Use.cash=es ∧
    spent Use.forFather b.entries+b.unpaid.father=d.father ∧
    spent Use.forSon b.entries+b.unpaid.son=d.son ∧
    spent Use.forFather b.entries+spent Use.forSon b.entries+spent Use.extra b.entries=transferred es ∧
    ∀ r ∈ b.entries, r.cash.what.recipient=21 → 0<r.forFather → canReceive r.cash.time a=true := by
  induction w with
  | stop d => simp [spent,transferred]
  | @paid d e es r z h _ ih =>
    obtain ⟨x,y,q,l⟩ := balanced _ _ _ _ h
    obtain ⟨k,s,u,g,b⟩ := ih
    simp only [add,spent,transferred,List.map_cons,k,h.1]
    refine ⟨trivial,by omega,by omega,by omega,?_⟩
    intro m j
    rcases List.mem_cons.mp j with rfl|t
    · simpa only [h.1] using l
    · exact b _ t

def books (a : Letter) (t : Moment) (ps : List Cash) (q : Choice.Rule) :=
  match shares q with
  | some [(20,x),(21,y)] => if opened t ps then plans a ⟨x,y⟩ (seen t ps) else []
  | _ => []

theorem books_iff (a t ps q b) : b ∈ books a t ps q ↔
    opened t ps=true ∧ ∃ x y, shares q=some [(20,x),(21,y)] ∧ x+y=100 ∧
      Course a ⟨x,y⟩ (seen t ps) b := by
  cases k : shares q with
  | none => simp [books,k]
  | some rows =>
    obtain ⟨x,y,rfl,u⟩ := Choice.dividedPrice _ _ k
    cases p : opened t ps <;> simp [books,k,p,whole]
    exact ⟨fun h => ⟨x,y,⟨rfl,rfl⟩,u,h⟩,fun ⟨_,_,⟨rfl,rfl⟩,_,g⟩ => g⟩

theorem nonempty (a t ps q) (m : opened t ps=true) (k : ∃ rows, shares q=some rows) :
    ∃ b, b ∈ books a t ps q := by
  obtain ⟨rows,l⟩ := k
  obtain ⟨x,y,rfl,u⟩ := Choice.dividedPrice _ _ l
  obtain ⟨b,g⟩ := existsBook a ⟨x,y⟩ (seen t ps)
  exact ⟨b,(books_iff ..).mpr ⟨m,x,y,l,u,(whole ..).mp g⟩⟩

def splitCases (v : Reading) (d : Choice.Record) (a t ps) :=
  (Choice.rules v tractor .holders d).map (fun q => (q,books a t ps q))
end Dogma.Plural.Farm.Mandate
