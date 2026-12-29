import Dogma.GuaranteeDossier
import Dogma.GuaranteeOriginal
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Faith.Particular
open Dogma.Guarantee



structure Cover where
  secured : Bond
  arose : Moment
  document : Undertaking
  sending : Intake.Dispatch

def verified (k : Cover) (b : Bond) (c : Item Call) (t : Moment) :=
  let g := k.document
  k.secured==b && k.arose.earlier c.time && c.time.through t &&
    c.what.independent && b.debtor != b.creditor && b.conduct==.doAct && decide (0<b.units) &&
    g.id==c.deal && c.deal != b.deal && g.secured==b.key && c.what.debt==b.key &&
    g.parties.principal==b.debtor && g.parties.named==b.creditor &&
    g.parties.guarantor==c.what.bank && c.what.principal==b.debtor && c.what.beneficiary==b.creditor &&
    c.what.bank != b.debtor && c.what.bank != b.creditor &&
    moneyFor b.object g.object &&
    Intake.checked k.sending g k.sending.filing silent c.time==some (.nominal b.units)

def Matches (k : Cover) (b : Bond) (c : Item Call) (t : Moment) :=
  let g := k.document
  k.secured=b ∧ k.arose.earlier c.time=true ∧ c.time.through t=true ∧
  c.what.independent=true ∧ b.debtor≠b.creditor ∧ b.conduct=.doAct ∧ 0<b.units ∧
  g.id=c.deal ∧ c.deal≠b.deal ∧ g.secured=b.key ∧ c.what.debt=b.key ∧
  g.parties.principal=b.debtor ∧ g.parties.named=b.creditor ∧
  g.parties.guarantor=c.what.bank ∧ c.what.principal=b.debtor ∧ c.what.beneficiary=b.creditor ∧
  c.what.bank≠b.debtor ∧ c.what.bank≠b.creditor ∧
  (∃ m, b.object=Object.money m ∧ g.object=Obligations.IndependentGuarantee.Subject.money m) ∧
  k.sending.text=g ∧ Intake.Left k.sending c.time ∧
  Intake.inspect (Intake.original k.sending) (Intake.chronology k.sending silent c.time) c.time=
    .nominal b.units

theorem verified_iff (k b c t) : verified k b c t=true ↔ Matches k b c t := by
  simp [verified,Matches,money_iff,Intake.exactText,and_assoc]

def beforeCall (b : Bond) (c : Item Call) (xs : List (Item Delivery)) :=
  xs.filter fun p => p.deal==b.deal && p.time.earlier c.time

def clean (k : Cover) (b : Bond) (c : Item Call) (xs : List (Item Delivery)) :=
  let ys := beforeCall b c xs
  Trace.ordered ys && ys.all (fun p => p.uid != c.uid && p.uid != b.source && k.arose.earlier p.time)

def evaluated (k : Cover) (b : Bond) (c : Item Call) (t : Moment) (xs : List (Item Delivery)) :=
  if verified k b c t && clean k b c xs then
    let account := balance b c.time (beforeCall b c xs)
    let s := Assurance.mk c.what.independent (account.openAmount==0) true c.what.enrichment
    (assurance s).map fun z => (account,z.1,z.2)
  else none

theorem inspectPayments (k b c t xs a defense bad) :
    evaluated k b c t xs=some (a,defense,bad) ↔
    Matches k b c t ∧ Trace.Admissible (beforeCall b c xs) ∧
    (∀ p ∈ beforeCall b c xs, p.uid≠c.uid ∧ p.uid≠b.source ∧ k.arose.earlier p.time=true) ∧
    (∃ n, Received b c.time (beforeCall b c xs) n ∧ Balances b.units n a) ∧
    defense=false ∧ (bad=true ↔ a.openAmount=0 ∧ c.what.enrichment=true) := by
  have fixed : verified k b c t=true → c.what.independent=true :=
    fun h => ((verified_iff ..).mp h).2.2.2.1
  have ok : clean k b c xs=true ↔ Trace.Admissible (beforeCall b c xs) ∧
      ∀ p ∈ beforeCall b c xs, p.uid≠c.uid ∧ p.uid≠b.source ∧ k.arose.earlier p.time=true := by
    simp [clean,Trace.ordered_iff,List.all_eq_true,and_assoc]
  simp only [←verified_iff,←balance_iff,←and_assoc (a:=Trace.Admissible _),←ok]
  cases h : verified k b c t with
  | false => simp [evaluated,h]
  | true =>
    cases j : clean k b c xs with
    | false => simp [evaluated,h,j]
    | true =>
      simp only [evaluated,h,j,fixed h,Bool.and_self,if_true,assurance,Option.map,Option.some.injEq,
        Prod.mk.injEq,true_and,Bool.and_true]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; simp
      rintro ⟨rfl,rfl,g⟩
      exact ⟨rfl,rfl,by rw [Bool.eq_iff_iff];simp [g]⟩

theorem paidInFull (k b c t xs a d) (ok : evaluated k b c t xs=some (a,d,true)) :
    d=false ∧ c.what.enrichment=true ∧
      ∃ n, Received b c.time (beforeCall b c xs) n ∧ b.units≤n := by
  obtain ⟨_,_,_,⟨n,r,v⟩,u,y⟩ := (inspectPayments ..).mp ok
  obtain ⟨noneLeft,goal⟩ := y.mp rfl
  have w := (settle_iff ..).mpr v
  exact ⟨u,goal,n,r,(exhausted_iff ..).mp (by rw [w,noneLeft])⟩

def protection : Cover := ⟨Origin.b,⟨1,0⟩,promised,⟨promised,Call.prescribed,
  ⟨8,30,20,⟨1,1⟩,.dispatched,true⟩,.prohibited,none⟩⟩
def use (xs : List (Item Delivery)) (g := protection) (c := call) (b := Origin.b) :=
  evaluated g b c ⟨3,5⟩ xs
def half := {paid with what:={paid.what with units:=2}}
def first := {half with uid:=2,time:=⟨2,1⟩}
def over := {paid with what:={paid.what with units:=5}}
def good := some (Account.mk 4 0 0,false,true)
def part := some (Account.mk 2 2 0,false,false)

theorem installments :
    use [paid]=good ∧ use [first,half]=good ∧
    use [over]=some (⟨4,0,1⟩,false,true) ∧
    use [first,{half with time:=⟨3,2⟩}]=part ∧ use [first,{half with time:=⟨3,3⟩}]=part ∧
    use [first,{half with what:={half.what with recipient:=21}}]=part ∧
    use [first,{half with what:={half.what with giver:=22}}]=part ∧
    use [first,{half with deal:=9}]=part ∧ use [first,{half with what:={half.what with forKey:=6}}]=part ∧
    use [first,{half with uid:=2}]=none ∧ use [first,first]=none ∧
    use [first,half] protection {call with what:={call.what with enrichment:=false}}=
      some (⟨4,0,0⟩,false,false) ∧
    use [first,half] protection call {Origin.b with source:=9}=none ∧
    use [first,half] protection call {Origin.b with basis:=.injury}=none ∧
    use [first,half] {protection with sending:={protection.sending with
      step:={protection.sending.step with atTime:=⟨3,3⟩}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Faith.Particular
