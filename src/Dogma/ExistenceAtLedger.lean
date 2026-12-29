import Dogma.CessionPresence
import Dogma.CessionTermsAt
import Dogma.CessionLastHolder

set_option autoImplicit false
namespace Dogma.Cession.ExistenceAt
open Prospect
open TermsAt (Address identify)





structure Query where
  terms : Agreement
  target : Address
  point : Moment
  seen : Moment
  deriving DecidableEq, Repr

abbrev Entry := Item Mail.Action
abbrev Row := Key × Entry
abbrev Stamp := Address × Moment

structure Book where
  closed : Option Stamp
  births : List Sale
  journal : List Row := []
  ends : List Stamp := []
  box : Mail.Box := ⟨.writing,[],[]⟩
  deriving DecidableEq, Repr

def keyOf : Mail.Action → Key
  | .pay p => p.forKey
  | .pass m _ _ => m.key



def debtorOf : Mail.Action → Person
  | .pay p => p.giver
  | .pass m _ _ => m.debtor

def entries (q : Query) (b : Book) : List Entry :=
  (b.journal.filter fun r => r.1 == q.target.source && r.2.deal == q.target.deal &&
    keyOf r.2.what == q.target.key && debtorOf r.2.what == q.target.debtor &&
    r.2.time.through q.point).map Prod.snd

theorem entry_iff (q b e) : e ∈ entries q b ↔
    (q.target.source,e) ∈ b.journal ∧ e.deal = q.target.deal ∧
      keyOf e.what = q.target.key ∧ debtorOf e.what = q.target.debtor ∧ e.time.through q.point = true := by
  simp [entries,List.mem_map,List.mem_filter,and_assoc]
  constructor
  · rintro ⟨⟨a,y⟩,m,h,d,k,w,t,j⟩
    cases h; cases j; exact ⟨m,d,k,w,t⟩
  exact fun ⟨m,d,k,w,t⟩ => ⟨_,m,rfl,d,k,w,t,rfl⟩

def births (q : Query) (b : Book) :=
  (stock b.births q.point).filter fun x => identify x.right == q.target

theorem birth_iff (q b x) : x ∈ births q b ↔
    x ∈ b.births ∧ x.born.through q.point = true ∧ identify x.right = q.target := by
  simp [births,List.mem_filter,stock_iff,and_assoc]

def stops (q : Query) (b : Book) :=
  (b.ends.filter fun p => p.1 == q.target && p.2.through q.point).map Prod.snd

theorem stop_iff (q b t) : t ∈ stops q b ↔
    (q.target,t) ∈ b.ends ∧ t.through q.point = true := by
  simp [stops,List.mem_map,List.mem_filter,and_assoc]
  constructor
  · rintro ⟨⟨a,y⟩,m,h,d,j⟩
    cases h; cases j; exact ⟨m,d⟩
  exact fun ⟨m,d⟩ => ⟨_,m,rfl,d,rfl⟩

def known (q : Query) (b : Book) :=
  b.closed.any fun f => f.1 == q.target && f.2.inside q.point q.seen

def Closed (q : Query) (b : Book) :=
  ∃ d, b.closed = some (q.target,d) ∧ q.point.through d = true ∧ d.through q.seen = true

theorem known_iff (q b) : known q b = true ↔ Closed q b := by
  cases h : b.closed with
  | none => simp [known,Closed,h,Option.any]
  | some p => cases p; simp [known,Closed,h,Option.any,Moment.inside,and_assoc]



def coherent (q : Query) (b : Book) (x : Sale) :=
  x.right.char == Kind.ordinary && onMoney x.right.b && decide (0 < x.right.b.units) &&
  x.right.b.debtor != x.right.b.creditor && Trace.ordered (entries q b) &&
  (entries q b).all fun e => e.uid != q.terms.id && x.born.earlier e.time && e.time.earlier q.point

def Record (q : Query) (b : Book) (x : Sale) (s : Mail.State) :=
  Closed q b ∧ births q b = [x] ∧ x.right.char = .ordinary ∧ onMoney x.right.b = true ∧
  0 < x.right.b.units ∧ x.right.b.debtor ≠ x.right.b.creditor ∧ Trace.Admissible (entries q b) ∧
  (∀ e ∈ entries q b, e.uid ≠ q.terms.id ∧ x.born.earlier e.time = true ∧
     e.time.earlier q.point = true) ∧
  Mail.History b.box (Mail.beginAt x.right) (entries q b) s

def replay (q : Query) (b : Book) (x : Sale) :=
  if known q b && births q b == [x] && coherent q b x then
    Mail.run b.box (Mail.beginAt x.right) (entries q b) else none

theorem replay_iff (q b x s) : replay q b x = some s ↔ Record q b x s := by
  have g (v : Bool) (z : Option Mail.State) : (if v then z else none) = some s ↔ v = true ∧ z = some s := by cases v <;> simp
  simp [replay,g,coherent,Record,known_iff,Trace.ordered_iff,List.all_eq_true,
    Mail.run_iff,and_assoc]




def termination (q : Query) (b : Book) (x : Sale) (s : Mail.State) (d : Moment) :=
  x.born.earlier d && decide (0 < s.current.b.units) &&
    (entries q b).all fun e => e.time.earlier d

def Ends (q : Query) (b : Book) (x : Sale) (s : Mail.State) (d : Moment) :=
  stops q b = [d] ∧ x.born.earlier d = true ∧ 0 < s.current.b.units ∧
    ∀ e ∈ entries q b, e.time.earlier d = true

inductive View where
  | unborn
  | ended (date : Moment)
  | account (origin : Sale) (state : Mail.State)
  deriving DecidableEq, Repr

def observe (q : Query) (b : Book) : Option View :=
  match births q b with
  | [] => if known q b && entries q b == [] && stops q b == [] then some .unborn else none
  | [x] => do
    let s ← replay q b x
    match stops q b with
    | [] => some (.account x s)
    | [d] => if termination q b x s d then some (.ended d) else none
    | _ => none
  | _ => none

def Missing (q : Query) (b : Book) :=
  Closed q b ∧ births q b = [] ∧ entries q b = [] ∧ stops q b = []

def Accounted (q : Query) (b : Book) (x : Sale) (s : Mail.State) :=
  Record q b x s ∧ stops q b = []

def Explains (q : Query) (b : Book) : View → Prop
  | .unborn => Missing q b
  | .ended d => ∃ x s, Record q b x s ∧ Ends q b x s d
  | .account x s => Accounted q b x s

theorem observe_iff (q b v) : observe q b = some v ↔ Explains q b v := by
  constructor
  · unfold observe
    split
    · split
      · rename_i k
        simp only [Bool.and_eq_true,known_iff,beq_iff_eq] at k
        intro e
        cases e
        exact ⟨k.1.1,by assumption,k.1.2,k.2⟩
      simp
    · intro h
      obtain ⟨s,r,e⟩ := (Option.bind_eq_some ..).mp h
      have f := (replay_iff ..).mp r
      split at e
      · cases e
        exact ⟨f,by assumption⟩
      · split at e
        · rename_i t
          simp only [termination,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at t
          cases e
          exact ⟨_,_,f,by assumption,t.1.1,t.1.2,t.2⟩
        contradiction
      contradiction
    simp
  cases v with
  | unborn =>
    rintro ⟨k,i,e,t⟩
    simp [observe,i,e,t,(known_iff ..).mpr k]
  | account x s =>
    rintro ⟨f,t⟩
    simp [observe,f.2.1,(replay_iff ..).mpr f,t]
  | ended d =>
    rintro ⟨x,s,f,t,h,n,all⟩
    simp [observe,f.2.1,(replay_iff ..).mpr f,t,termination,h,n,List.all_eq_true]
    exact all

theorem unknown_iff (q b) : observe q b = none ↔ ¬ ∃ v, Explains q b v := by
  simp only [← observe_iff]
  cases observe q b <;> simp

def View.units : View → Nat
  | .account _ s => s.current.b.units
  | _ => 0

def amount (q : Query) (b : Book) := View.units <$> observe q b

theorem positive_iff (q b n) (pos : 0 < n) :
    amount q b = some n ↔ ∃ x s, Accounted q b x s ∧ s.current.b.units = n := by
  rw [amount,Option.map_eq_some]
  constructor
  · rintro ⟨v,h,k⟩
    cases v with
    | account x s => exact ⟨x,s,(observe_iff ..).mp h,k⟩
    | _ => exact False.elim ((Nat.ne_of_gt pos) k.symm)
  rintro ⟨x,s,h,k⟩
  exact ⟨.account x s,(observe_iff ..).mpr h,k⟩

theorem zero_iff (q b) :
    amount q b = some 0 ↔ Missing q b ∨ (∃ x s d, Record q b x s ∧ Ends q b x s d) ∨
      ∃ x s, Accounted q b x s ∧ x.right.b.units = s.toHolder + s.toOthers := by
  rw [amount,Option.map_eq_some]
  have sum (x s) (h : Accounted q b x s) :
      s.current.b.units + s.toHolder + s.toOthers = x.right.b.units :=
    (Mail.balance _ _ _ _ h.1.2.2.2.2.2.2.2.2).1.trans (by simp [Mail.assigned,Mail.beginAt])
  constructor
  · rintro ⟨v,h,k⟩
    have e := (observe_iff ..).mp h
    cases v with
    | unborn => exact .inl e
    | ended d => obtain ⟨x,s,g⟩ := e; exact .inr (.inl ⟨x,s,d,g⟩)
    | account x s =>
      have r := sum x s e
      change s.current.b.units = 0 at k
      exact .inr (.inr ⟨x,s,e,by omega⟩)
  rintro (h|⟨x,s,d,h⟩|⟨x,s,h,k⟩)
  · exact ⟨.unborn,(observe_iff ..).mpr h,rfl⟩
  · exact ⟨.ended d,(observe_iff ..).mpr ⟨x,s,h⟩,rfl⟩
  have z := sum x s h
  exact ⟨.account x s,(observe_iff ..).mpr h,show s.current.b.units = 0 by omega⟩

theorem origin {q b x s} (r : Record q b x s) :
    x ∈ b.births ∧ x.born.through q.point = true ∧ identify x.right = q.target :=
  (birth_iff ..).mp (by rw [r.2.1]; simp)

theorem balance {q b x s} (r : Record q b x s) :
    s.current.b.units + s.toHolder + s.toOthers = x.right.b.units ∧
    s.toHolder + s.toOthers + s.ineffective = Mail.cash (entries q b) ∧ Mail.Holder.Agrees s := by
  have h := r.2.2.2.2.2.2.2.2
  have g := Mail.balance _ _ _ _ h
  simp only [Mail.assigned,Mail.paid,Mail.beginAt,Nat.add_zero,Nat.zero_add] at g
  exact ⟨g.1,g.2,Mail.Holder.throughout _ _ _ _ h rfl⟩

end Dogma.Cession.ExistenceAt
