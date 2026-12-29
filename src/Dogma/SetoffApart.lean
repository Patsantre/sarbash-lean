import Dogma.SetoffForm





set_option autoImplicit false
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart
open Foreign (Tender)

def atSend (m : Moment) (t : Tender) : Tender :=
  {t with frame:={t.frame with proposal:={t.frame.proposal with time:=m}}}

def sample (f : Form) : Form := {f with delegated:=f.delegated.map (atSend f.planned)}
def trial (b : Book) : Book :=
  {b with claims:={b.claims with delegated:=b.claims.delegated.map (atSend b.claims.notice.time)}}

theorem notPayment (b) :
    (trial b).paid=b.paid ∧ (trial b).original=b.original ∧
    (trial b).claims.notice=b.claims.notice ∧ (trial b).claims.active=b.claims.active ∧
    (trial b).claims.passive=b.claims.passive := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem form (f n k) : trial (text f n)=text (sample f) n ∧
    trial (delivered (text f n) k)=delivered (text (sample f) n) k := ⟨rfl,rfl⟩




def stable (v : Reading) (paid : List (Item Delivery)) (m : Moment) (a : Term)
    (t : Tender) (r : Foreign.Reason) :=
  let h := t.frame.proposal.time
  h.through m && paid.all (fun e => e.time.earlier h) &&
    t.frame.directions.all (fun e => !e.time.through m || e.time.through h) &&
    t.frame.intact && Foreign.usable t && decide (r ∈ Foreign.grounds v.parties t) &&
    usableCause a t.due r

def Stable (v : Reading) (paid : List (Item Delivery)) (m : Moment) (a : Term)
    (t : Tender) (r : Foreign.Reason) :=
  let h := t.frame.proposal.time
  h.through m=true ∧ (∀ e∈paid, e.time.earlier h=true) ∧
    (∀ e∈t.frame.directions, e.time.through m=true → e.time.through h=true) ∧
    t.frame.intact=true ∧ Foreign.Proper t ∧ Foreign.Cause v.parties t r ∧
    (r=.overdue → a=.on t.due)

theorem stable_iff (v paid m a t r) : stable v paid m a t r=true ↔ Stable v paid m a t r := by
  have cond (x y : Bool) : (!x || y)=true ↔ (x=true → y=true) := by
    cases x <;> cases y <;> decide
  simp only [stable,Stable,Bool.and_eq_true,List.all_eq_true,cond,Foreign.usable_iff,
    decide_eq_true_eq,Foreign.grounds_iff,reason_iff,and_assoc]

def known (v : Reading) (b : Book) (r : Foreign.Reason) :=
  b.claims.delegated.any fun t => stable v b.paid b.claims.notice.time b.claims.passive.term t r

def Prior (v : Reading) (b : Book) (r : Foreign.Reason) :=
  ∃ t, b.claims.delegated=some t ∧ Stable v b.paid b.claims.notice.time b.claims.passive.term t r

theorem known_iff (v b r) : known v b r=true ↔ Prior v b r := by
  cases e : b.claims.delegated <;> simp [known,Prior,e,Option.any,stable_iff]

def records (v : Reading) (s : Size) (b : Book) (cut : Moment) :=
  (report v (trial b) .sent s cut).filter (fun z => known v b z.role)

theorem records_iff (v s b cut z) : z ∈ records v s b cut ↔
    Finding v (trial b) .sent s cut z ∧ Prior v b z.role := by
  simp [records,List.mem_filter,reported,known_iff]

theorem preserved (v s b cut z) (h : z ∈ records v s b cut) :
    z.balance.net=amount b.claims ∧
    z.balance.left+z.balance.net+z.balance.cash=b.original.units ∧
    z.balance.counter+z.balance.net=b.claims.active.b.units :=
  (conserved (List.mem_filter.mp h).1).2

theorem unserved (v s b cut) (h : b.claims.notice.what.received=none) :
    records v s b cut=[] := by
  simp [records,report,trial,h]

end Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart
