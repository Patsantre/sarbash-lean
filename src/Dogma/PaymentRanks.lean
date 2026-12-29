import Dogma.TeamPair
import Dogma.PromiseLedger







set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks
open Refund (Case)

structure File where
  c : Case
  force : Option Form
  sheet : Allocation.Sheet

def debt (c : Case) := c.form.header.debt
def prior (c : Case) := Pair.outlay c (debt c).debtor
def expense (c : Case) := Pair.outlay c c.payer
def events (c : Case) := receipts c.bank c.cut



def ordered (c : Case) :=
  decide (c.payer ∈ c.form.header.members) && c.settled.through c.cut &&
  decide (0 < expense c) && (events c).all fun e =>
    (e.what.delivery.giver == (debt c).debtor && e.time.earlier c.settled) ||
    (e.what.delivery.giver == c.payer && e.time == c.settled)

def Sequence (c : Case) :=
  c.payer ∈ c.form.header.members ∧ c.settled.through c.cut=true ∧
  0 < expense c ∧ ∀ e ∈ events c,
    (e.what.delivery.giver=(debt c).debtor ∧ e.time.earlier c.settled=true) ∨
    (e.what.delivery.giver=c.payer ∧ e.time=c.settled)

theorem ordered_iff (c) : ordered c=true ↔ Sequence c := by
  simp [ordered,Sequence,List.all_eq_true,and_assoc]

def ask (x : File) (who : List Person) :=
  Allocation.run x.c.form x.c.signatures x.c.due x.c.cut who x.c.bank x.force x.sheet

def left (x : File) (r : Rule) (who : List Person) :=
  capacity r (debt x.c).debtor who (Allocation.amount x.sheet x.c.bank x.c.cut) x.c.form.parts

def Ledger (x : File) (r : Rule) :=
  CanAsk x.c.form x.c.signatures x.c.due r [(debt x.c).debtor]
    (Allocation.amount x.sheet x.c.bank x.c.cut) ∧
  Allocation.Booked x.c.form x.c.signatures x.c.due x.c.cut r x.c.bank x.force x.sheet

theorem ledger_iff (x r n) :
    read x.c.form=some r ∧ ask x [(debt x.c).debtor]=some n ↔
    Ledger x r ∧ n=left x r [(debt x.c).debtor] := by
  unfold ask
  rw [Allocation.result]
  constructor
  · rintro ⟨u,s,a,b,t⟩
    have eq := Option.some.inj (u.symm.trans a.2.1)
    subst s
    exact ⟨⟨a,b⟩,t⟩
  · rintro ⟨⟨a,b⟩,t⟩
    exact ⟨a.2.1,r,a,b,t⟩

theorem creditor_iff {x r} (h : Ledger x r) (who n) :
    ask x who=some n ↔ who≠[] ∧
    (∀ i ∈ who, i ∈ (debt x.c).debtor::x.c.form.header.members) ∧ n=left x r who := by
  unfold ask
  rw [Allocation.result]
  constructor
  · rintro ⟨s,a,_,t⟩
    have eq := Option.some.inj (h.1.2.1.symm.trans a.2.1)
    subst s
    exact ⟨a.2.2.1,a.2.2.2.1,t⟩
  · rintro ⟨w,k,t⟩
    exact ⟨r,⟨h.1.1,h.1.2.1,w,k,h.1.2.2.2.2⟩,h.2,t⟩

theorem distinct {x r} (h : Ledger x r) (s : Sequence x.c) :
    (debt x.c).debtor ≠ x.c.payer := by
  have names := ((united_iff ..).mp h.1.1).2.2.2.1.2.1
  cases names with
  | add d _ =>
    intro k
    apply d
    rw [show x.c.form.header.debt.debtor=x.c.payer from k]
    exact List.mem_cons_of_mem _ s.1

theorem cash {x r} (h : Ledger x r) (s : Sequence x.c) :
    total (fun _ => true) (events x.c)=prior x.c+expense x.c ∧
    left x r [(debt x.c).debtor]+prior x.c+expense x.c=(debt x.c).units := by
  have a : total (fun _ => true) (events x.c)=prior x.c+expense x.c :=
    (Pair.splitSum _ _ _ (distinct h s) (fun e k => (s.2.2.2 e k).imp And.left And.left)).symm
  have b := ((ledger_iff x r _).mpr ⟨h,rfl⟩).2
  have g := Allocation.fully b (.inr (List.mem_cons_self ..))
  exact ⟨a,by rw [Nat.add_assoc,←a]; exact g⟩




def opening (x : File) (r : Rule) : Nat :=
  let c := x.c
  let due := (debt c).units-prior c
  match r with
  | .all => due
  | .overlap p => min due (Allocation.towards p c.form.parts)
  | .each => capacity .each (debt c).debtor [c.payer]
      (Allocation.paidOn x.sheet · ((events c).filter fun e =>
        e.what.delivery.giver == (debt c).debtor)) c.form.parts

def Facts (x : File) (r : Rule) :=
  Ledger x r ∧ Sequence x.c ∧
  expense x.c + left x r [x.c.payer] = opening x r



def external (x : File) : Option (Rule × Promise.Result) :=
  (read x.c.form).bind fun r =>
  (ask x [(debt x.c).debtor]).bind fun n =>
  let a := left x r [x.c.payer]
  if ordered x.c && (expense x.c+a == opening x r) then
    some (r,⟨n,expense x.c,a⟩)
  else none

def Statement (x : File) (r : Rule) (z : Promise.Result) :=
  Facts x r ∧ z.creditor+prior x.c+z.successor=(debt x.c).units ∧
  z.successor=expense x.c ∧ z.freeLimit=left x r [x.c.payer]

theorem external_iff (x r z) : external x=some (r,z) ↔ Statement x r z := by
  simp only [external,Option.bind_eq_some]
  constructor
  · rintro ⟨s,u,n,k,b⟩
    split at b
    · rename_i a
      simp only [Bool.and_eq_true,ordered_iff,beq_iff_eq] at a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj b)
      obtain ⟨h,rfl⟩ := (ledger_iff ..).mp ⟨u,k⟩
      exact ⟨⟨h,a⟩,(cash h a.1).2,rfl,rfl⟩
    · cases b
  · obtain ⟨n,p,q⟩ := z
    rintro ⟨⟨h,t,g⟩,bal,eq,cap⟩
    change p=expense x.c at eq
    change q=left x r [x.c.payer] at cap
    subst p q
    have m : n=left x r [(debt x.c).debtor] :=
      Nat.add_right_cancel (Nat.add_right_cancel (bal.trans (cash h t).2.symm))
    obtain ⟨u,k⟩ := (ledger_iff ..).mpr ⟨h,m⟩
    exact ⟨r,u,n,k,by simp [(ordered_iff _).mpr t,g]⟩

theorem posted_iff (x r z) : external x=some (r,z) ↔
    Facts x r ∧ Promise.post ((debt x.c).units-prior x.c) (opening x r) (expense x.c)=some z := by
  rw [external_iff,Promise.post_iff]
  constructor
  · rintro ⟨h,a,b,c⟩
    exact ⟨h,by omega,b,by rw [b,c,h.2.2]⟩
  · rintro ⟨h,a,b,c⟩
    have j := (cash h.1 h.2.1).2
    have k := h.2.2
    exact ⟨h,by omega,b,by omega⟩

theorem transfers {x r z} (ok : external x=some (r,z)) :
    0<z.successor ∧ z.successor+prior x.c≤(debt x.c).units ∧
    (z.successor=(debt x.c).units ↔ prior x.c=0 ∧ z.creditor=0) ∧
    ask x [x.c.payer]=some z.freeLimit ∧
    ask x [(debt x.c).debtor]=some z.creditor := by
  obtain ⟨h,a,b,c⟩ := (external_iff ..).mp ok
  have k := h.2.1
  have u := k.2.2.1
  refine ⟨by omega,by omega,by omega,(creditor_iff h.1 ..).mpr ⟨by simp,?_,c⟩,?_⟩
  · simp [k.1]
  · have g := (cash h.1 k).2
    exact ((ledger_iff ..).mpr ⟨h.1,by omega⟩).2

def successor (c : Case) (z : Promise.Result) : Bond :=
  {debt c with creditor:=c.payer,units:=z.successor}

theorem title_iff {x r z} (ok : external x=some (r,z)) (d k n) :
    Owes (successor x.c z) d k (debt x.c).conduct (debt x.c).object n ↔
    d=(debt x.c).debtor ∧ k=x.c.payer ∧ n=expense x.c := by
  simp [Owes,successor,((external_iff ..).mp ok).2.2.1,eq_comm]


theorem accessible {x r z} (ok : external x=some (r,z)) {who n} (g : ask x who=some n) :
    n≤z.creditor := by
  obtain ⟨h,t,b,_⟩ := (external_iff ..).mp ok
  have m := (Allocation.conserved g).1
  rw [show total (fun _ => true) (receipts x.c.bank x.c.cut) =
    prior x.c + expense x.c from (cash h.1 h.2.1).1] at m
  unfold debt at t
  omega






def splitWire (due cap sent : Nat) : Option (Promise.Result × Nat) :=
  (Routes.Tape.add ⟨⟨due,cap⟩,0,0⟩ (.suretyPaid sent)).map fun w =>
    (⟨w.debt.face,sent-w.excessP,w.debt.free⟩,w.excessP)

def Attribution (due cap sent : Nat) (z : Promise.Result) (extra : Nat) :=
  z.creditor+z.successor=due ∧ z.freeLimit+z.successor=cap ∧
  z.successor+extra=sent ∧ (z.creditor=0 ∨ z.freeLimit=0 ∨ extra=0)

theorem splitWire_iff (due cap sent z extra) :
    splitWire due cap sent=some (z,extra) ↔ Attribution due cap sent z extra := by
  cases z
  simp only [splitWire,Routes.Tape.add,Option.map,Option.some.injEq,Prod.mk.injEq,
    Promise.Result.mk.injEq,Attribution]
  omega

def emptyBank (x : File) := {x with c:={x.c with bank:=[]}}

def Quote (x : File) (r : Rule) (cap : Nat) :=
  CanAsk x.c.form x.c.signatures x.c.due r [x.c.payer]
    (Allocation.amount x.sheet [] x.c.cut) ∧
  Allocation.Booked x.c.form x.c.signatures x.c.due x.c.cut r [] x.force x.sheet ∧
  cap=left (emptyBank x) r [x.c.payer]

theorem quote_iff (x r cap) :
    read x.c.form=some r ∧ ask (emptyBank x) [x.c.payer]=some cap ↔ Quote x r cap := by
  unfold ask
  rw [Allocation.result]
  constructor
  · rintro ⟨k,s,g,t⟩
    have u := Option.some.inj (k.symm.trans g.2.1)
    subst s
    exact ⟨g,t⟩
  · rintro ⟨g,t⟩
    exact ⟨g.2.1,r,g,t⟩

def wire (x : File) : Option (Rule × Promise.Result × Nat) :=
  (read x.c.form).bind fun r =>
    (ask (emptyBank x) [x.c.payer]).bind fun cap =>
      if ordered x.c && ((events x.c).length == 1) &&
        checks x.c.form x.c.signatures x.c.due x.c.cut r x.c.bank then
        (splitWire (debt x.c).units cap (expense x.c)).bind fun w => some (r,w)
      else none

theorem wire_iff (x r z extra) : wire x=some (r,z,extra) ↔
    Sequence x.c ∧ (events x.c).length=1 ∧
    Fair x.c.form x.c.signatures x.c.due x.c.cut r x.c.bank ∧
    ∃ cap, Quote x r cap ∧ Attribution (debt x.c).units cap (expense x.c) z extra := by
  simp only [wire,Option.bind_eq_some]
  constructor
  · rintro ⟨s,k,cap,g,w⟩
    split at w
    · rename_i test
      simp only [Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at w
      obtain ⟨p,e,rfl,rfl⟩ := w
      simp only [Bool.and_eq_true,ordered_iff,beq_iff_eq,fair_iff] at test
      exact ⟨test.1.1,test.1.2,test.2,cap,(quote_iff ..).mp ⟨k,g⟩,(splitWire_iff ..).mp e⟩
    · cases w
  · rintro ⟨s,len,f,cap,q,p⟩
    obtain ⟨k,g⟩ := (quote_iff ..).mpr q
    refine ⟨r,k,cap,g,?_⟩
    simp [(ordered_iff ..).mpr s,len,(fair_iff ..).mpr f,(splitWire_iff ..).mpr p]

end Dogma.Personal.Team.Book.Account.PaymentRanks
