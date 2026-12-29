import Dogma.OriginalReceiptDuty



set_option autoImplicit false
namespace Dogma.Personal.DocumentPortion
open Transfer Transfer.SuretyOutcome
open OriginalReceipt (Applied applied_iff Admissible ready ready_iff Usual usual_iff atAmount)
open Transfer.Collateral (Case titleOf)
abbrev MoneyEvent := Item Delivery
abbrev Book := List Cession.Receipt

structure Tender where
  basis : Key
  cash : MoneyEvent
  deriving Repr, DecidableEq



structure Side where
  debt : Bond
  terms : Replacement.Attributes
  birth : Moment
  previous : List MoneyEvent
  own : Option Instrument

structure Input where
  c : Cover
  a : Joint
  other : Option Side
  prior : List Tender
  complete : Evidence

def sideCover (x : Input) (b : Side) : Cover :=
  {x.c with i := b.own.getD x.c.i, original := b.debt, terms := b.terms}

def sideAccount (x : Input) (b : Side) : Joint :=
  {x.a with birth := b.birth, previous := b.previous}

def address (b : Bond) := (b.deal,b.key)
def target (e : MoneyEvent) := (e.deal,e.what.forKey)

def single (i : Instrument) (k : Key) :=
  match i.scope with
  | .specified j => j == k
  | _ => false

def separate (i : Instrument) (b : Side) : Prop :=
  match b.own with
  | none => True
  | some j => i.id ≠ j.id ∧ i.surety = j.surety ∧ i.debtor = j.debtor ∧
      i.creditor = j.creditor ∧ single j b.debt.key = true

instance (i b) : Decidable (separate i b) := by
  unfold separate
  cases b.own <;> infer_instance

def sideOK (x : Input) : Bool :=
  match x.other with
  | none => true
  | some b =>
    decide (address x.c.original ≠ address b.debt ∧ x.c.original.object = b.debt.object ∧
      separate x.c.i b) && ready (sideCover x b) (sideAccount x b) &&
      EventKeys.disjoint b.previous x.a.previous

def SideFacts (x : Input) : Prop :=
  match x.other with
  | none => True
  | some b => address x.c.original ≠ address b.debt ∧ x.c.original.object = b.debt.object ∧
      separate x.c.i b ∧ Admissible (sideCover x b) (sideAccount x b) ∧
      ∀ e ∈ b.previous, ∀ m ∈ x.a.previous, e.uid ≠ m.uid

theorem side_iff (x) : sideOK x = true ↔ SideFacts x := by
  unfold sideOK SideFacts
  cases x.other <;> simp [ready_iff,EventKeys.disjoint_iff,and_assoc]

def priorCash (x : Input) := x.prior.map Tender.cash
def otherCash (x : Input) := (x.other.map Side.previous).getD []
def debtors (x : Input) := x.a.previous ++ otherCash x



def checks (x : Input) :=
  ready x.c x.a && sideOK x && x.complete == .yes && Trace.ordered (priorCash x) &&
  (priorCash x).all (fun e => e.time.earlier x.a.actual.time &&
    e.uid != x.a.actual.uid && (debtors x).all fun m =>
      e.uid != m.uid && (decide (target e ≠ target m ∨ e.time ≠ m.time)))

def Checked (x : Input) :=
  Admissible x.c x.a ∧ SideFacts x ∧ x.complete = .yes ∧ Trace.Admissible (priorCash x) ∧
  ∀ e ∈ priorCash x, e.time.earlier x.a.actual.time = true ∧ e.uid ≠ x.a.actual.uid ∧
    ∀ m ∈ debtors x, e.uid ≠ m.uid ∧ (target e ≠ target m ∨ e.time ≠ m.time)

theorem checks_iff (x) : checks x = true ↔ Checked x := by
  simp only [checks,Checked,Bool.and_eq_true,ready_iff,side_iff,beq_iff_eq,
    Trace.ordered_iff,List.all_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc]



def total (p : Cession.Receipt → Bool) : Book → Nat
  | [] => 0
  | e :: es => (if p e then e.attributed else 0) + total p es

def moved (c : Cover) := total (fun e => decide (target e.delivery = address c.original))
def spent (c : Cover) := total (fun e => e.basis == c.i.id)
def left (c : Cover) (rs : Book) (n : Nat) := c.original.units - n - moved c rs
def free (c : Cover) (rs : Book) (d : Nat) :=
  (c.i.totalPaymentLimit.map (· - spent c rs)).getD d

def posting (c : Cover) (a : Joint) (rs : Book) (d u : Nat) : Case :=
  let b := atAmount c a d u
  {b with payment := {b.payment with alreadySpent := spent c rs}}

def direct (c : Cover) (a : Joint) := volume c.original a.actual.time a.previous
def balance (c : Cover) (a : Joint) (rs : Book) := left c rs (direct c a)
def share (c : Cover) (a : Joint) (rs : Book) :=
  let d := balance c a rs
  min (min d a.actual.what.units) (free c rs d)
def current (c a rs) := posting c a rs (balance c a rs) (share c a rs)
def convey (c a rs) := titleOf (current c a rs)

theorem posting_facts (c a rs d u) :
    (posting c a rs d u).payment.paid = ⟨c.i.id,a.actual,u⟩ ∧
    (posting c a rs d u).payment.secured = c.original ∧
    remaining (posting c a rs d u).payment = free c rs d ∧
    (posting c a rs d u).payment.alreadySpent = spent c rs ∧
    (posting c a rs d u).paid.total = u := ⟨rfl,rfl,rfl,rfl,rfl⟩



def Basis (c : Cover) (a : Joint) (rs : Book) (n u : Nat) :=
  let d := left c rs n
  let b := posting c a rs d u
  Applied d (free c rs d) a.actual.what.units u ∧
  Papers.bound b.payment (items d) b.paid = true ∧ Usual c .title ∧ Law b.payment a.cut

def Portion (c : Cover) (a : Joint) (rs : Book) (z : Result) :=
  ∃ n, Received c.original a.actual.time a.previous n ∧ ∃ u,
    Basis c a rs n u ∧ made (posting c a rs (left c rs n) u).payment = z

theorem portion_iff (c a rs z) : convey c a rs = some z ↔ Portion c a rs z := by
  unfold convey titleOf
  rw [Papers.convey_iff]
  simp only [Portion,Basis,← received_iff,exists_eq_left',applied_iff,← usual_iff,and_assoc]
  rfl

theorem titleFacts {c a rs z} (h : Portion c a rs z) :
    result (current c a rs).payment a.cut = some z :=
  (title ..).mpr ((Papers.convey_iff ..).mp ((portion_iff ..).mpr h)).2.2

theorem amounts {c a rs z} (h : Portion c a rs z) :
    z.successor = {c.original with creditor := c.i.surety, units := share c a rs} ∧
    z.date = a.actual.time ∧ z.terms = c.terms ∧ 0 < z.successor.units ∧
    z.successor.units = share c a rs ∧
    Applied (balance c a rs) (free c rs (balance c a rs)) a.actual.what.units z.successor.units ∧
    z.held + z.successor.units + moved c rs + direct c a = c.original.units ∧
    z.successor.units + (a.actual.what.units - z.successor.units) = a.actual.what.units := by
  have t := titleFacts h
  obtain ⟨_,_,_,_,terms,date,eq,sum,_⟩ := extent _ _ _ t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pay,_⟩ := ((title ..).mp t).1
  have pos : 0 < share c a rs := pay.2.2.2.2.2.2.2.1
  change z.successor.units = share c a rs at eq
  change z.held + z.successor.units = balance c a rs at sum
  have al : Applied (balance c a rs) (free c rs (balance c a rs)) a.actual.what.units
      z.successor.units := (applied_iff ..).mpr eq.symm
  refine ⟨(fixedInstrument _ _ _ t).2,date,terms,by omega,eq,al,?_,?_⟩
  · unfold balance left at sum
    omega
  · have le := al.2.2.1
    omega

theorem parties {c a rs z} (h : Portion c a rs z) :
    target a.actual = address c.original ∧ a.actual.what.giver = c.i.surety ∧
    a.actual.what.recipient = c.original.creditor ∧ a.actual.what.object = c.original.object ∧
    c.original.creditor = c.i.creditor ∧ a.actual.time.through a.cut = true := by
  obtain ⟨_,sel,_,_,_,_,time,_,_,_,_,pay,_⟩ := ((title ..).mp (titleFacts h)).1
  obtain ⟨_,_,deal,key,g,r,obj,_⟩ := pay
  exact ⟨Prod.ext deal key,g,r,obj,((selected ..).mp sel).2.1,time⟩



def line (x : Input) (t : Tender) : Option (Cover × Joint) :=
  if target t.cash = address x.c.original then some (x.c,x.a)
  else x.other.map fun b => (sideCover x b,sideAccount x b)

def atTender (a : Joint) (t : Tender) := {a with actual := t.cash, cut := t.cash.time}
def item (t : Tender) (z : Result) : Cession.Receipt := ⟨t.basis,t.cash,z.successor.units⟩

def enter (x : Input) (rs : Book) (t : Tender) : Option Cession.Receipt := do
  let ca ← line x t
  let c := ca.1
  let a := ca.2
  if t.basis = c.i.id ∧ c.terms.due.through t.cash.time = true then
    let z ← convey c (atTender a t) rs
    some (item t z)
  else none

def Entry (x : Input) (rs : Book) (t : Tender) (e : Cession.Receipt) :=
  ∃ c a, line x t = some (c,a) ∧ t.basis = c.i.id ∧
    c.terms.due.through t.cash.time = true ∧ ∃ z,
    Portion c (atTender a t) rs z ∧ item t z = e

theorem enter_iff (x rs t e) : enter x rs t = some e ↔ Entry x rs t e := by
  simp only [enter,bind,Option.bind_eq_some,Entry,← portion_iff]
  constructor
  · rintro ⟨⟨c,a⟩,l,g⟩
    split at g
    · rename_i ok
      obtain ⟨z,u,k⟩ := (Option.bind_eq_some ..).mp g
      exact ⟨_,_,l,ok.1,ok.2,z,u,Option.some.inj k⟩
    contradiction
  rintro ⟨c,a,l,i,u,z,h,rfl⟩
  exact ⟨_,l,by simp only [i,u,and_self,if_true,h,Option.bind]⟩


def walk (x : Input) : Book → List Tender → Option Book
  | rs, [] => some rs
  | rs, t :: ts => (enter x rs t).bind fun e => walk x (e :: rs) ts

inductive Steps (x : Input) : Book → List Tender → Book → Prop
  | nil (rs) : Steps x rs [] rs
  | cons {rs t ts e ys} : Entry x rs t e → Steps x (e :: rs) ts ys → Steps x rs (t :: ts) ys

theorem walk_iff (x rs ts ys) : walk x rs ts = some ys ↔ Steps x rs ts ys := by
  induction ts generalizing rs with
  | nil =>
    simp only [walk,Option.some.injEq]
    exact ⟨by rintro rfl; exact .nil _,fun h => by cases h; rfl⟩
  | cons t ts ih =>
    simp only [walk,Option.bind_eq_some,enter_iff,ih]
    exact ⟨fun ⟨_,e,k⟩ => .cons e k,fun h => by cases h with | cons e k => exact ⟨_,e,k⟩⟩

def book (x : Input) := if checks x then walk x [] x.prior else none
def History (x : Input) (rs : Book) := Checked x ∧ Steps x [] x.prior rs

theorem history_iff (x rs) : book x = some rs ↔ History x rs := by
  cases h : checks x <;> simp [book,History,← checks_iff,← walk_iff,h]

def transfer (x : Input) : Option (Book × Result) := do
  let rs ← book x
  let z ← convey x.c x.a rs
  some (rs,z)

def Established (x : Input) (rs : Book) (z : Result) :=
  History x rs ∧ Portion x.c x.a rs z

theorem transfer_iff (x rs z) : transfer x = some (rs,z) ↔ Established x rs z := by
  simp only [transfer,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq,
    Established,← history_iff,← portion_iff]
  constructor
  · rintro ⟨_,b,_,g,rfl,rfl⟩
    exact ⟨b,g⟩
  exact fun ⟨b,g⟩ => ⟨_,b,_,g,rfl,rfl⟩



def original (e : Cession.Receipt) : Tender := ⟨e.basis,e.delivery⟩

theorem entries {x rs ts ys} (h : Steps x rs ts ys) :
    ys.map original = ts.reverse ++ rs.map original := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

theorem receipts {x rs} (h : History x rs) : rs.map original = x.prior.reverse := by
  simpa using entries h.2

theorem charged {x rs t e} (h : Entry x rs t e) :
    original e = t ∧ 0 < e.attributed ∧ e.attributed ≤ t.cash.what.units ∧
      ∃ c a, line x t = some (c,a) ∧ e.basis = c.i.id ∧ target e.delivery = address c.original ∧
        e.delivery.what.giver = c.i.surety ∧ e.delivery.what.recipient = c.i.creditor ∧
        moved c (e :: rs) = moved c rs + e.attributed ∧
        spent c (e :: rs) = spent c rs + e.attributed ∧
        (∀ n, c.i.totalPaymentLimit = some n → spent c (e :: rs) ≤ n) := by
  obtain ⟨c,a,l,k,_,z,p,rfl⟩ := h
  obtain ⟨_,_,_,pos,_,al,_⟩ := amounts p
  obtain ⟨d,g,r,_,i,_⟩ := parties p
  have key : target t.cash = address c.original := d
  have one : moved c (item t z :: rs) = moved c rs + z.successor.units := by
    simp [moved,total,item,key,Nat.add_comm]
  have cost : spent c (item t z :: rs) = spent c rs + z.successor.units := by
    simp [spent,total,item,k,Nat.add_comm]
  refine ⟨rfl,pos,al.2.2.1,c,a,l,k,d,g,r.trans i,one,cost,?_⟩
  intro n eq
  have le := al.2.1
  simp only [free,eq,Option.map,Option.getD] at le
  rw [cost]
  omega

theorem mainInstrument {x : Input} (h : SideFacts x) {t c a}
    (l : line x t = some (c,a)) (i : c.i.id = x.c.i.id) : c.i = x.c.i := by
  unfold line at l
  split at l
  · cases l
    rfl
  cases o : x.other with
  | none => simp [o] at l
  | some b =>
    rw [o] at l
    cases l
    unfold SideFacts at h
    rw [o] at h
    have g : separate x.c.i b := h.2.2.1
    change (b.own.getD x.c.i).id = x.c.i.id at i
    change b.own.getD x.c.i = x.c.i
    unfold separate at g
    cases u : b.own with
    | none => rfl
    | some j =>
      rw [u] at g i
      exact (g.1 i.symm).elim

theorem budget {x rs ts ys} (h : Steps x rs ts ys) (side : SideFacts x)
    {n} (limit : x.c.i.totalPaymentLimit = some n) (start : spent x.c rs ≤ n) :
    spent x.c ys ≤ n := by
  induction h with
  | nil => exact start
  | @cons rs t _ e _ h _ ih =>
    apply ih
    by_cases k : e.basis = x.c.i.id
    · obtain ⟨_,_,_,c,a,l,b,_,_,_,_,_,cap⟩ := charged h
      have eq := mainInstrument side l (b.symm.trans k)
      have bound := cap n (by rw [eq,limit])
      simpa only [spent,eq] using bound
    · simpa [spent,total,k] using start

theorem within {x rs z} (h : Established x rs z) {n}
    (limit : x.c.i.totalPaymentLimit = some n) :
    spent x.c rs + z.successor.units ≤ n ∧
    (z.successor.units < balance x.c x.a rs → z.successor.units < x.a.actual.what.units →
      spent x.c rs + z.successor.units = n) := by
  obtain ⟨_,_,_,pos,_,al,_⟩ := amounts h.2
  simp only [Applied,free,limit,Option.map,Option.getD] at al
  omega

theorem exhausted {x rs} (h : History x rs)
    (zero : balance x.c x.a rs = 0 ∨ free x.c rs (balance x.c x.a rs) = 0 ∨
      x.a.actual.what.units = 0) : transfer x = none := by
  cases g : transfer x with
  | none => rfl
  | some v =>
    obtain ⟨ys,z⟩ := v
    obtain ⟨b,p⟩ := (transfer_iff ..).mp g
    have eq := Option.some.inj (((history_iff ..).mpr b).symm.trans ((history_iff ..).mpr h))
    subst ys
    obtain ⟨_,_,_,pos,_,al,_⟩ := amounts p
    unfold Applied at al
    omega

end Dogma.Personal.DocumentPortion
