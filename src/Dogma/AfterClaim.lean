import Dogma.AfterClaimLedger




set_option autoImplicit false
namespace Dogma.Guarantee.AfterClaim
open Review (Dates Span Clock)
open BankNegative (Book State quota received spent addressed timelyPaid throughTerm)



def seen (b : Book) (t : Moment) (yes : Bool) :=
  Review.Parcel.recognized (Ceiling.Delay.record b.x) t b.x.chosen &&
    b.x.chosen.positive==yes

def Seen (b : Book) (t : Moment) (yes : Bool) : Prop :=
  let d := b.x.chosen
  let y := Ceiling.Delay.record b.x
  b.x.d.text.id=d.guarantee ∧ b.x.request.main.demand=d.demand ∧
  b.x.d.text.parties.guarantor=d.bank ∧
  (Review.Parcel.date y t b.x.request.main).earlier d.made=true ∧
  d.made.through t=true ∧
  (∀ a ∈ b.x.request.additions, Review.Parcel.accepted y t a=true →
    (Review.Parcel.date y t a).earlier d.made=true) ∧ d.positive=yes

theorem seen_iff (b t yes) : seen b t yes=true ↔ Seen b t yes := by
  simp only [seen,Seen,Bool.and_eq_true,beq_iff_eq,Review.Parcel.afterAll,and_assoc]
  rfl



def ordered (b : Book) (t : Moment) (yes : Bool) :=
  seen b t yes && BankNegative.After.consistentAt b.x t

def Act (b : Book) (t : Moment) (yes : Bool) :=
  Seen b t yes ∧ BankNegative.After.consistentAt b.x t=true

theorem ordered_iff (b t yes) : ordered b t yes=true ↔ Act b t yes := by
  simp only [ordered,Act,Bool.and_eq_true,seen_iff]

def inspect (b : Book) (t : Moment) (v : Span) (u : Clock) : Option State :=
  if u=.common then
    (debit b t v).map fun z =>
      ⟨z.1,z.2,ordered b t false && decide (received b.x b.x.chosen.made<quota b),
        decide (z.1.last<t.day ∧ timelyPaid b t z.1<quota b)⟩
  else none

def Outcome (b : Book) (t : Moment) (v : Span) (u : Clock) (s : State) :=
  u=.common ∧ Facts b t v s.period s.balance ∧
  (s.wrongful=true ↔ Act b t false ∧ received b.x b.x.chosen.made<quota b) ∧
  (s.delayed=true ↔ s.period.last<t.day ∧ timelyPaid b t s.period<quota b)

theorem inspect_iff (b t v u s) : inspect b t v u=some s ↔ Outcome b t v u s := by
  cases u with
  | reviewOnly => simp [inspect,Outcome]
  | common =>
    simp only [inspect,Outcome,if_true,Option.map_eq_some',true_and,←debit_iff,←ordered_iff]
    constructor
    · rintro ⟨⟨w,n⟩,h,rfl⟩
      exact ⟨h,by simp,by simp⟩
    · cases s with
      | mk w n r d =>
        rintro ⟨h,a,k⟩
        refine ⟨(w,n),h,?_⟩
        have eq : r=(ordered b t false && decide (received b.x b.x.chosen.made<quota b)) :=
          Bool.eq_iff_iff.mpr (by simpa using a)
        have late : d=decide (w.last<t.day ∧ timelyPaid b t w<quota b) :=
          Bool.eq_iff_iff.mpr (by simpa using k)
        rw [eq,late]

theorem funded {b t v u s} (h : inspect b t v u=some s) :
    s.balance+received b.x t=quota b ∧ s.balance+spent b.x t≤b.x.face ∧
    s.balance+received b.x t≤b.x.request.requested :=
  allocation ((inspect_iff ..).mp h).2.1



theorem reasons {b t v u s} (h : inspect b t v u=some s) (p : 0<s.balance) :
    (s.delayed=true ↔ s.period.last<t.day) ∧
    (s.wrongful=true ↔ Act b t false) := by
  obtain ⟨_,a,r,d⟩ := (inspect_iff ..).mp h
  have eq := (allocation a).1
  have past := throughTerm b t s.period
  rw [d,r]
  refine ⟨⟨And.left,fun g => ⟨g,by omega⟩⟩,And.left,fun z => ⟨z,?_⟩⟩
  have le : received b.x b.x.chosen.made≤received b.x t :=
    Ceiling.Delay.Court.later _ _ _ _ z.1.2.2.2.2.1
  omega

theorem delay_iff {b t v u s} (h : inspect b t v u=some s) :
    s.delayed=true ↔ s.period.last<t.day ∧
      (timelyPaid b t s.period=0 ∧ 0<quota b ∨
       0<timelyPaid b t s.period ∧ timelyPaid b t s.period<quota b) := by
  rw [((inspect_iff ..).mp h).2.2.2]
  omega





inductive Reading where
  | arrears | either | approved | requireDenial
  deriving Repr, DecidableEq

def available (b : Book) (t : Moment) (s : State) : Reading → Bool
  | .arrears => s.delayed
  | .either => s.protected
  | .approved => s.delayed && ordered b t true
  | .requireDenial => s.delayed && s.wrongful

def Ground (b : Book) (t : Moment) (w : Dates) : Reading → Prop
  | .arrears => w.last<t.day
  | .either => Act b t false ∨ w.last<t.day
  | .approved => w.last<t.day ∧ Act b t true
  | .requireDenial => w.last<t.day ∧ Act b t false

theorem available_iff {b t v u s} (h : inspect b t v u=some s) (p : 0<s.balance) (r) :
    available b t s r=true ↔ Ground b t s.period r := by
  obtain ⟨d,a⟩ := reasons h p
  cases r <;> simp only [available,Ground,State.protected,Bool.or_eq_true,Bool.and_eq_true,
    ordered_iff,d,a]


def claim (b : Book) (t : Moment) (v : Span) (u : Clock) (r : Reading) := do
  let s ← inspect b t v u
  if available b t s r && decide (0<s.balance) then some (addressed b t s.balance) else none

def Action (b : Book) (t : Moment) (v : Span) (u : Clock) (r : Reading)
    (p : Ceiling.Delay.Demand) :=
  u=.common ∧ ∃ w n, Facts b t v w n ∧ 0<n ∧ Ground b t w r ∧ p=addressed b t n

theorem claim_iff (b t v u r p) : claim b t v u r=some p ↔ Action b t v u r p := by
  constructor
  · intro k
    cases h : inspect b t v u with
    | none => simp [claim,h] at k
    | some s =>
      simp [claim,h] at k
      obtain ⟨c,f,_⟩ := (inspect_iff ..).mp h
      exact ⟨c,_,_,f,k.1.2,(available_iff h k.1.2 r).mp k.1.1,k.2.symm⟩
  · rintro ⟨rfl,w,n,f,pos,g,rfl⟩
    let s : State := ⟨w,n,ordered b t false && decide (received b.x b.x.chosen.made<quota b),
      decide (w.last<t.day ∧ timelyPaid b t w<quota b)⟩
    have h : inspect b t v .common=some s := by simp [inspect,(debit_iff ..).mpr f,s]
    have a := (available_iff h pos r).mpr g
    simp [claim,h,a,show 0<s.balance from pos]



theorem atCut {b t v w n} (f : Facts b t v w n) (r p) :
    claim b t v .common r=some p ↔
      0<n ∧ Ground b t w r ∧ p=addressed b t n := by
  rw [claim_iff]
  constructor
  · rintro ⟨_,z,k,g,h,a,e⟩
    have same := Option.some.inj (((debit_iff ..).mpr f).symm.trans ((debit_iff ..).mpr g))
    cases same
    exact ⟨h,a,e⟩
  · exact fun ⟨h,a,e⟩ => ⟨rfl,w,n,f,h,a,e⟩



theorem alternatives {b t v p} (h : claim b t v .common .arrears=some p) :
    claim b t v .common .either=some p ∧
    (claim b t v .common .requireDenial=some p ↔ Act b t false) ∧
    (claim b t v .common .approved=some p ↔ Act b t true) := by
  obtain ⟨_,w,n,f,k,g,rfl⟩ := (claim_iff ..).mp h
  change w.last<t.day at g
  simp only [atCut f,Ground,g,k,or_true,true_and,and_true]



theorem arrears_iff (b t v p) :
    claim b t v .common .arrears=some p ↔
      ∃ w n, Facts b t v w n ∧ w.last<t.day ∧ received b.x t<quota b ∧
        p=addressed b t (quota b-received b.x t) := by
  rw [claim_iff]
  simp only [Action,Ground,true_and]
  constructor
  · rintro ⟨w,n,f,k,l,rfl⟩
    have z := (allocation f).1
    exact ⟨w,n,f,l,by omega,by rw [show quota b-received b.x t=n by omega]⟩
  · rintro ⟨w,n,f,l,k,rfl⟩
    have z := (allocation f).1
    exact ⟨w,n,f,by omega,l,by rw [show quota b-received b.x t=n by omega]⟩



theorem independent (b t v u) (d : Review.Parcel.Decision) :
    claim {b with x:={b.x with chosen:=d}} t v u .arrears=claim b t v u .arrears := by
  let c := {b with x:={b.x with chosen:=d}}
  have same : debit c t v=debit b t v := rfl
  change claim c t v u .arrears=_
  simp only [claim,inspect,same]
  cases u <;> cases debit b t v <;> rfl



theorem timely_iff {b t v u s} (h : inspect b t v u=some s) (past : s.period.last<t.day) :
    (s.balance=0 ∧ s.delayed=false) ↔ timelyPaid b t s.period=quota b := by
  have a := (funded h).1
  have bound := throughTerm b t s.period
  rw [Bool.eq_false_iff,Ne,((inspect_iff ..).mp h).2.2.2]
  omega

theorem proper {b t v u s} (h : inspect b t v u=some s)
    (full : timelyPaid b t s.period=quota b) (clean : ¬Act b t false)
    (d : BankNegative.Terms) (r : Reading) :
    s.balance=0 ∧ s.protected=false ∧ claim b t v u r=none ∧
    BankNegative.extra b t s d=some BankNegative.zero ∧ spent b.x t≤b.x.face := by
  obtain ⟨_,_,a,k⟩ := (inspect_iff ..).mp h
  obtain ⟨e,m,_⟩ := funded h
  have le := throughTerm b t s.period
  have n : s.balance=0 := by omega
  have i : s.wrongful=false := Bool.eq_false_iff.mpr (fun z => clean (a.mp z).1)
  have j : s.delayed=false := Bool.eq_false_iff.mpr (fun z => by have := (k.mp z).2; omega)
  exact ⟨n,by simp [State.protected,i,j],by simp [claim,h,n],
    by simp [BankNegative.extra,j],by omega⟩

end Dogma.Guarantee.AfterClaim
