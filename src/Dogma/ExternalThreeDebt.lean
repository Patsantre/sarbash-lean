import Dogma.ExternalThreeFacts
import Dogma.GuaranteeCostAudit






set_option autoImplicit false
namespace Dogma.Guarantee.ExternalThree
open Ledger (History Payment allowed applyTo total)

structure File where
  current : Pause.Maturity.File
  currency : Key
  cut : Moment
  others : Register.Docket := []
  agreement : Option End.Accord.Deal := none

def text (i : File) := i.current.copy.sent.text
def movements (i : File) := i.current.paid.filter (fun e => e.time.through i.cut)
def onCall (i : File) :=
  total (applyTo (text i) i.current.request.main.demand i.cut) (movements i)



def book (i : File) : End.Accord.Case :=
  ⟨i.current.copy.sent,false,i.current.copy.signed,i.current.face,
   if 0<onCall i then i.current.request::i.others else i.others,
   i.current.paid,i.agreement,[],i.cut⟩

def received (i : File) := End.Accord.paid (book i)
def funds (i : File) := settle i.current.face (received i)
def room (i : File) :=
  min (funds i).openAmount (i.current.request.requested-onCall i)



theorem funds_iff (i a n) :
    funds i=a ∧ room i=n ↔
    Balances i.current.face (received i) a ∧ n≤a.openAmount ∧
      n≤i.current.request.requested-onCall i ∧
      (n=a.openAmount ∨ n=i.current.request.requested-onCall i) := by
  rw [←settle_iff]
  change funds i=a ∧ room i=n ↔ funds i=a ∧ _
  apply and_congr_right
  rintro rfl
  unfold room
  omega

theorem at_limit (i) :
    ((funds i).openAmount=0 ↔ i.current.face≤received i) ∧
    (0<(funds i).openAmount ↔ received i<i.current.face) ∧
    (0<room i ↔ received i<i.current.face ∧ onCall i<i.current.request.requested) := by
  simp only [room,funds,settle]
  omega

theorem ledger (i : File) (h : End.Accord.Original (book i)) :
    Ledger.balance (text i) i.current.request.main.demand i.current.face
      i.current.request.requested i.cut (movements i) =
    some ⟨i.current.face,(funds i).openAmount,room i⟩ := by
  have fixed : (text i).quantity=.fixed i.current.face := h.2.2.2.2.2.2.1.1
  rw [Ledger.report_iff]
  exact ⟨h.2.2.2.2.2.1,by rw [fixed]; exact .inl rfl,rfl,rfl,rfl⟩

theorem count_append (p : Item Payment → Bool) (xs ys : History) :
    total p (xs ++ ys) = total p xs + total p ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change total p (a::(xs ++ ys))=_
    rw [total,ih,total,Nat.add_assoc]



theorem installments (g t cap) (xs ys : History) :
    let count := total (allowed g t)
    let old := settle cap (count xs)
    let more := settle old.openAmount (count ys)
    let whole := settle cap (count (xs ++ ys))
    more.openAmount=whole.openAmount ∧
      old.credited+more.credited=whole.credited ∧
      (whole.openAmount=0 ↔ cap≤count xs+count ys) := by
  simp only [count_append]
  exact ⟨(consume_twice ..).1,(consume_twice ..).2,exhausted_iff ..⟩

def checked (i : File) :=
  i.current.copy.laterDay.isNone && three (text i).parties &&
    (text i).object==.money i.currency &&
    i.others.all (fun r => r.main.demand != i.current.request.main.demand) &&
    Cost.Audit.complete .demand (book i) i.current.stamps

def Checked (i : File) :=
  i.current.copy.laterDay=none ∧ three (text i).parties=true ∧
  (text i).object=.money i.currency ∧
  (∀ r ∈ i.others, r.main.demand≠i.current.request.main.demand) ∧
  Cost.Audit.Checked .demand (book i) i.current.stamps

theorem checked_iff (i) : checked i=true ↔ Checked i := by
  cases a : i.current.copy.laterDay <;>
    simp [checked,Checked,a,List.all_eq_true,Cost.Audit.all_iff,and_assoc]



def obligation (i : File) (n : Nat) : Bond :=
  let g := text i
  ⟨g.id,g.id,g.id,.guarantee,g.parties.guarantor,g.parties.named,.doAct,.money i.currency,n⟩



def standing (i : File) : Option (Option Bond) :=
  if checked i then
    (End.Accord.assess .term (book i)).map fun ended =>
      if ended then none else some (obligation i (funds i).openAmount)
  else none

def Live (i : File) :=
  Checked i ∧ End.Accord.Original (book i) ∧ received i<i.current.face ∧
    i.cut.day≤(text i).last ∧ ¬End.Accord.Agreed (book i)

def Ended (i : File) :=
  Checked i ∧ End.Accord.Original (book i) ∧
    (received i=i.current.face ∨ (text i).last<i.cut.day ∨ End.Accord.Agreed (book i))

theorem standing_iff (i b) : standing i=some (some b) ↔
    Live i ∧ b=obligation i (i.current.face-received i) := by
  have stay : Live i ↔ Checked i ∧ End.Accord.assess .term (book i)=some false := by
    rw [End.Accord.stays]
    simp [Live,received,book,text,End.Accord.text]
  rw [stay,←checked_iff]
  unfold standing
  cases checked i <;> cases End.Accord.assess .term (book i) with
  | none => simp
  | some v => cases v <;> simp [funds,settle,eq_comm]

theorem ended_iff (i) : standing i=some none ↔ Ended i := by
  have stop : Ended i ↔ Checked i ∧ End.Accord.assess .term (book i)=some true := by
    rw [End.Accord.ends]
    simp only [Ended,received,book,text,End.Accord.text,true_and,or_true,and_true]
  rw [stop,←checked_iff]
  unfold standing
  cases checked i <;> cases End.Accord.assess .term (book i) with
  | none => simp
  | some v => cases v <;> simp

theorem remaining (i b) (h : standing i=some (some b)) :
    b.basis=.guarantee ∧ b.key=(text i).id ∧
    Owes b (text i).parties.guarantor (text i).parties.named .doAct (.money i.currency)
      (i.current.face-received i) ∧
    0<b.units ∧ b.units+received i=i.current.face ∧
    room i+received i≤i.current.face ∧ room i+onCall i≤i.current.request.requested := by
  obtain ⟨⟨_,valid,lt,_,_⟩,rfl⟩ := (standing_iff ..).mp h
  have le : onCall i≤i.current.request.requested := by
    by_cases p : 0<onCall i
    · have all := valid.2.2.2.2.2.2.1.2.2.1
      have mem : i.current.request ∈ (book i).requests := by simp [book,p]
      exact (all _ mem).2.2.2.2.2.1
    · omega
  refine ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  simp only [obligation,room,funds,settle]
  omega

end Dogma.Guarantee.ExternalThree
