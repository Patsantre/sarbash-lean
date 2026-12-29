import Dogma.TeamAllocationSum




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Priority
open Obligations.Surety (Reply)
inductive Mode where | all | any
  deriving DecidableEq, Repr
structure Agreement where
  book : Form
  front : List Person
  last : Person
  rule : Mode
  deriving DecidableEq, Repr
abbrev Assent := Item (Person × Agreement)
def extract (s : Assent) : Sign := ⟨s.uid,s.deal,s.time,(s.what.1,s.what.2.book)⟩
structure Request where
  on : Agreement
  sender : Person
  target : Person
  handed : Bool
  deriving DecidableEq, Repr
abbrev Letter := Item Request
structure File where
  a : Agreement
  signs : List Assent
  due : Moment
  steps : List Letter
  bank : List Line
  route : Routes.Source
  reply : Reply
  direct : Nat

def valid (f : File) :=
  let a := f.a
  let v := a.book
  read v == some .all &&
  decide (a.last ∈ v.header.members) && !a.front.isEmpty &&
  EventKeys.distinct (a.last::a.front) &&
  a.front.all (fun i => decide (i ∈ v.header.members)) &&
  v.header.members.all (fun i => decide (i ∈ a.last::a.front)) &&
  f.signs.all (fun s => s.what.2==a && s.time.through f.due &&
    s.deal==v.header.debt.deal && decide (s.what.1 ∈ v.header.debt.creditor::v.header.members)) &&
  (v.header.debt.creditor::v.header.members).all (fun i => f.signs.any (fun s => s.what==(i,a)))

def Agreed (f : File) :=
  let a := f.a
  let v := a.book
  read v=some .all ∧ a.last ∈ v.header.members ∧ a.front≠[] ∧
  EventKeys.Unique (a.last::a.front) ∧
  (∀ i ∈ a.front, i ∈ v.header.members) ∧
  (∀ i ∈ v.header.members, i ∈ a.last::a.front) ∧
  (∀ s ∈ f.signs, s.what.2=a ∧ s.time.through f.due=true ∧
    s.deal=v.header.debt.deal ∧ s.what.1 ∈ v.header.debt.creditor::v.header.members) ∧
  ∀ i ∈ v.header.debt.creditor::v.header.members, ∃ s ∈ f.signs, s.what=(i,a)

theorem valid_iff (f) : valid f=true ↔ Agreed f := by
  have h (xs : List Person) : (!xs.isEmpty)=true ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
  simp only [valid,Agreed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,h,
    EventKeys.distinct_iff,List.all_eq_true,List.any_eq_true,and_assoc]

def directed (f : File) (i : Person) (e : Letter) :=
  e.deal==f.a.book.header.debt.deal && e.what.on==f.a &&
  e.what.sender==f.a.book.header.debt.creditor && e.what.target==i &&
  f.due.earlier e.time && e.what.handed
def Delivered (f : File) (i : Person) (e : Letter) :=
  e.deal=f.a.book.header.debt.deal ∧ e.what.on=f.a ∧
  e.what.sender=f.a.book.header.debt.creditor ∧ e.what.target=i ∧
  f.due.earlier e.time=true ∧ e.what.handed=true
theorem delivery (f i e) : directed f i e=true ↔ Delivered f i e := by
  simp [directed,Delivered,and_assoc]
def earlier (f : File) (d : Letter) (i : Person) :=
  f.steps.any (fun e => directed f i e && e.time.earlier d.time)
def Seen (f : File) (d : Letter) (i : Person) :=
  ∃ e ∈ f.steps, Delivered f i e ∧ e.time.earlier d.time=true
def ready (f : File) (d : Letter) :=
  match f.a.rule with
  | .all => f.a.front.all (earlier f d)
  | .any => f.a.front.any (earlier f d)
def Sequence (f : File) (d : Letter) :=
  match f.a.rule with
  | .all => ∀ i ∈ f.a.front, Seen f d i
  | .any => ∃ i ∈ f.a.front, Seen f d i
theorem sequence_iff (f d) : ready f d=true ↔ Sequence f d := by
  have h (i) : earlier f d i=true ↔ Seen f d i := by
    simp only [earlier,Seen,List.any_eq_true,Bool.and_eq_true,delivery]
  cases e : f.a.rule <;> simp only [ready,Sequence,e,List.all_eq_true,List.any_eq_true,h]



def history (f : File) (d : Letter) :=
  (f.steps.filter (fun e => e.time.through d.time)) ++ [d]
def register (f : File) (d : Letter) :=
  let xs := history f d
  let m := past f.bank d.time
  Trace.ordered xs && EventKeys.disjoint xs f.signs && EventKeys.disjoint xs m &&
  xs.all (fun x => m.all (fun e => x.time != e.time))

def Separated (f : File) (d : Letter) :=
  let xs := history f d
  let m := past f.bank d.time
  Trace.Admissible xs ∧ (∀ x ∈ xs, ∀ e ∈ f.signs, x.uid≠e.uid) ∧
    (∀ x ∈ xs, ∀ e ∈ m, x.uid≠e.uid) ∧ (∀ x ∈ xs, ∀ e ∈ m, x.time≠e.time)
theorem register_iff (f d) : register f d=true ↔ Separated f d := by
  simp only [register,Separated,Bool.and_eq_true,Trace.ordered_iff,
    EventKeys.disjoint_iff,List.all_eq_true,bne_iff_ne,and_assoc]

def unpaid (f : File) (d : Letter) (b : Allocation.Sheet) :=
  Allocation.run f.a.book (f.signs.map extract) f.due d.time [f.a.last] f.bank none b

def answer (f : File) (d : Letter) (b : Allocation.Sheet) :=
  if valid f && register f d && directed f f.a.last d then
    (unpaid f d b).map (fun n => reach f.route f.reply .secondAfterFirst
      (ready f d) n f.a.book.header.debt.units f.direct)
  else none

theorem amount (f d b n) : answer f d b=some n ↔
    Agreed f ∧ Separated f d ∧ Delivered f f.a.last d ∧
    ∃ m, unpaid f d b=some m ∧
      reach f.route f.reply .secondAfterFirst (ready f d) m f.a.book.header.debt.units f.direct=n := by
  have gate : (valid f && register f d && directed f f.a.last d)=true ↔
      Agreed f ∧ Separated f d ∧ Delivered f f.a.last d := by
    simp only [Bool.and_eq_true,valid_iff,register_iff,delivery,and_assoc]
  unfold answer
  split
  · rename_i g
    obtain ⟨a,y,w⟩ := gate.mp g
    cases unpaid f d b <;> simp [a,y,w]
  · rename_i g
    constructor
    · intro r; cases r
    exact fun ⟨x,y,w,_⟩ => False.elim (g (gate.mpr ⟨x,y,w⟩))

def MayDemand (f : File) (d : Letter) (b : Allocation.Sheet) (n : Nat) :=
  ∃ z, answer f d b=some z ∧ n≤z

theorem right (f d b n) (pos : 0<n) : MayDemand f d b n ↔
    Agreed f ∧ Separated f d ∧ Delivered f f.a.last d ∧ Sequence f d ∧
    ∃ m, unpaid f d b=some m ∧ n≤m ∧
      (f.route=.regular ∨ ((f.reply=.refused ∨ f.reply=.reasonableTimeExpired) ∧ n+f.direct≤m)) := by
  constructor
  · rintro ⟨z,p,q⟩
    obtain ⟨a,e,w,m,u,rfl⟩ := (amount ..).mp p
    obtain ⟨k,_,l,s⟩ := (stages _ _ _ _ _ _ _ _ pos).mp q
    exact ⟨a,e,w,(sequence_iff ..).mp (k.resolve_left (by decide)),m,u,l,s⟩
  · rintro ⟨a,e,w,r,m,u,l,s⟩
    have t := Allocation.fully u (.inl a.1)
    exact ⟨_,(amount ..).mpr ⟨a,e,w,m,u,rfl⟩,(stages _ _ _ _ _ _ _ _ pos).mpr
      ⟨.inr ((sequence_iff ..).mpr r),by omega,l,s⟩⟩

theorem bound {f d b n} (g : MayDemand f d b n) (h : 0<n) :
    n+total (fun _ => true) (receipts f.bank d.time)≤f.a.book.header.debt.units := by
  obtain ⟨a,_,_,_,m,p,l,_⟩ := (right _ _ _ _ h).mp g
  have t := Allocation.fully p (.inl a.1)
  omega

end Dogma.Personal.Team.Book.Account.Priority
