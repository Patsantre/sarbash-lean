import Dogma.Restoration




set_option autoImplicit false
namespace Dogma.Deposit

def publicAnswer (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (uninterested alreadyPaid noticeRequired : Bool) :=
  if noticeRequired && toNotify f d xs t != some none then none
  else result f d xs t uninterested alreadyPaid .publicUse

theorem public_iff (f d xs t u a n) :
    publicAnswer f d xs t u a n = some .state ↔
      Accounted f d xs t .held ∧ u=true ∧ a=true ∧
        (n=false ∨ ∃ e ∈ part xs t, e.what.move=.told) := by
  have ready : (toNotify f d xs t = some none) ↔
      (∃ p, Accounted f d xs t p) ∧ has (part xs t) .told=true := by
    simp only [←check_iff]
    unfold toNotify
    cases check f d xs t <;> cases has (part xs t) .told <;> simp [bind,Option.bind]
  rw [←has_iff]
  have eq := (compare_iff f d xs t u a 0).2.1
  unfold publicAnswer
  cases n with
  | false => simp [eq]
  | true =>
    by_cases h : toNotify f d xs t=some none
    · simp [h,eq,(ready.mp h).2]
    · have bad : ¬ (Accounted f d xs t .held ∧ has (part xs t) .told=true) :=
        fun w => h (ready.mpr ⟨⟨_,w.1⟩,w.2⟩)
      simp [h]
      intro j _ _
      cases k : has (part xs t) .told
      · rfl
      · exact False.elim (bad ⟨j,k⟩)

def incomeFor (f : File) (d : Contribution) (xs : Tape) (t : Moment) (r : Reading) (y : Yield) :=
  (check f d xs t).any fun p => d.accepted && fits d r p y

theorem income_iff (f d xs t r y) : incomeFor f d xs t r y=true ↔
    ∃ p, Accounted f d xs t p ∧ d.accepted=true ∧
      y.account = d.receipt.uid ∧ y.paidBuyer + y.paidSeller ≤ y.total ∧
      (0 < y.paidBuyer → p = .out .buyer) ∧
      (0 < y.paidSeller → p = .out .seller ∧ r = .author) := by
  simp only [incomeFor,←check_iff,←fits_iff]
  cases check f d xs t <;> simp [Option.any]

theorem sellerGrant (f d xs t r y) (h : incomeFor f d xs t r y=true) (s : 0<y.paidSeller) :
    Accounted f d xs t (.out .seller) ∧ r=.author ∧ y.paidBuyer=0 := by
  obtain ⟨p,q,_,_,_,j,k⟩ := (income_iff ..).mp h
  obtain ⟨rfl,rfl⟩ := k s
  refine ⟨q,rfl,?_⟩
  by_cases b : 0<y.paidBuyer
  · have := j b; contradiction
  · omega



def incomeOnSale (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (s : Sale) (r : Reading) (y : Yield) :=
  (saleCheck f d xs t s).any fun p => d.accepted && fits d r p y

theorem onSale_iff (f d xs t s r y) : incomeOnSale f d xs t s r y=true ↔
    ∃ p, saleCheck f d xs t s=some p ∧ d.accepted=true ∧ fits d r p y=true := by
  cases h : saleCheck f d xs t s <;> simp [incomeOnSale,h,Option.any]

theorem sellerOnSale (f d xs t s r y) (ok : incomeOnSale f d xs t s r y=true)
    (paid : 0<y.paidSeller) :
    left f xs t s=false ∧ Accounted f d xs t (.out .seller) ∧
    r=.author ∧ y.paidBuyer=0 := by
  obtain ⟨p,h,acc,v⟩ := (onSale_iff ..).mp ok
  obtain ⟨_,_,good,z⟩ := (saleCheck_iff ..).mp h
  obtain ⟨a,b,c,k⟩ := (fits_iff ..).mp v
  have w := sellerGrant f d xs t r y ((income_iff ..).mpr ⟨p,good,acc,a,b,c,k⟩) paid
  exact ⟨z.resolve_left (fun n => n (k paid).1),w⟩



def letterOnSale (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (s : Sale) (letter : Forgiveness.File) (blocked : Bool) :=
  if s.refusal=none ∧ (saleCheck f d xs t s).isSome=true then
    possible f d xs t letter (registered xs t s) blocked none
  else []

theorem letter_iff (f d xs t s letter blocked a) :
    a ∈ letterOnSale f d xs t s letter blocked ↔
    s.refusal=none ∧ (saleCheck f d xs t s).isSome=true ∧
      a ∈ possible f d xs t letter (registered xs t s) blocked none := by
  unfold letterOnSale
  split
  · rename_i h
    rw [and_iff_right h.1,and_iff_right h.2]
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun k => h ⟨k.1,k.2.1⟩

theorem earlierTitle (f d xs t s letter blocked a)
    (ok : a ∈ letterOnSale f d xs t s letter blocked) (demand : a.canDemand=true) :
    s.refusal=none ∧ blocked=false ∧ Accounted f d xs t (.out .buyer) ∧
    ∃ e ∈ payments (part xs t), ∃ v ∈ part xs t,
      v.time.earlier e.time=true ∧ v.what.move=.title s.land := by
  obtain ⟨free,_,x⟩ := (letter_iff ..).mp ok
  obtain ⟨_,_,p,_,g,_,_,_,_,rfl⟩ := (possible_iff ..).mp x
  obtain ⟨rfl,_,_,reg,j,_⟩ := (demand_iff ..).mp demand
  exact ⟨free,j,g,(registered_iff ..).mp reg⟩

namespace Trials

def timeAt (pos : Nat) :=
  let a := act realty 9 8 pos (.title 80)
  let p := disburse realty .buyer
  [sent realty,demandAt realty] ++ (if pos < 3 then [a,p] else [p,a])
def via (xs : Tape) (obstacle := false) :=
  balanceOnSale realty (tender realty) xs (endDay 8) (contract false none) obstacle

theorem beforeRefund :
    via (timeAt 2)=some ⟨.refunded,100,true⟩ ∧
    via (timeAt 4)=some ⟨.refunded,100,false⟩ ∧
    via (timeAt 2) true=some ⟨.refunded,100,false⟩ ∧
    via (apartment 81 .buyer)=some ⟨.refunded,100,false⟩ ∧
    via (timeAt 2 ++ [act realty 9 9 1 (.title 81)])=via (timeAt 2) ∧
    via (timeAt 2 ++ [act realty 9 8 7 (.title 81)])=none := by decide

def renounced (x : Bool) := contract x (some (cancellation 20 7 4))
def paperSale := promised paper (.title 80)
def paperReturn := [sent paperSale,demandAt paperSale,disburse paperSale .buyer]

theorem refusalBeforeTitle :
    view realty (apartment 80 .seller) (endDay 8)=some (.out .seller) ∧
    saleCheck realty (tender realty) (apartment 80 .seller) (endDay 8) (renounced false)=none ∧
    saleCheck realty (tender realty) (apartment 80 .seller) (endDay 8) (renounced true)=some (.out .seller) ∧
    view paperSale paperReturn (endDay 8)=some (.out .buyer) ∧
    following paperSale (tender paperSale) paperReturn (endDay 8) (renounced false) ⟨30,8,true⟩=false ∧
    following realty (tender realty) refunded (endDay 8) (renounced false) ⟨30,8,true⟩=true := by decide

theorem noticeVariants :
    publicAnswer money (tender money) warning moment true true false=some .state ∧
    publicAnswer money (tender money) warning moment true true true=none ∧
    toNotify money (tender money) warning moment=some (some (40,20)) ∧
    publicAnswer money (tender money) warning (endDay 6) true true true=some .state ∧
    publicAnswer money (tender money) warning (endDay 6) false true true=some .outside := by decide

theorem wholeRecord :
    let ledger := fun d r y => incomeFor money d (path 1 1) (endDay 8) r y
    let pay : Yield := ⟨1,7,0,7⟩
    ledger (tender money) .author pay=true ∧
    ledger (tender money) .text pay=false ∧
    ledger (tender money) .author {pay with account:=2}=false ∧
    ledger (tender money) .author {pay with paidSeller:=8}=false ∧
    ledger {tender money with accepted:=false} .author pay=false ∧
    incomeFor money (tender money) (path 1 1) (endDay 7) .author pay=false ∧
    incomeFor money (tender money) (path 0 1) (endDay 8) .text ⟨1,7,7,0⟩=true := by decide

def yieldAt (s : Sale) : Bool :=
  incomeOnSale realty (tender realty) (apartment 80 .seller) (endDay 8) s .author ⟨1,7,0,7⟩

theorem saleAndIncome :
    incomeFor realty (tender realty) (apartment 80 .seller) (endDay 8) .author ⟨1,7,0,7⟩=true ∧
    yieldAt (renounced false)=false ∧ yieldAt (renounced true)=true ∧
    yieldAt (contract false none)=true ∧ yieldAt {contract false none with land:=81}=false := by decide

def saleEffect (i : Nat) (x : Forgiveness.File) (s := contract false none) (b := false) :=
  letterOnSale realty (tender realty) (timeAt i) ⟨10,2⟩ s x b

theorem saleAndLetter :
    let no := {normal with mailed:=[sentBack 2]}
    saleEffect 2 no=[⟨.refunded,100,true⟩] ∧ saleEffect 4 no=[⟨.refunded,100,false⟩] ∧
    saleEffect 2 no (contract false none) true=[⟨.refunded,100,false⟩] ∧
    saleEffect 2 normal=[⟨.released,0,false⟩] ∧ saleEffect 4 normal=[⟨.released,0,false⟩] ∧
    saleEffect 2 no (renounced false)=[] ∧ saleEffect 2 no {contract false none with land:=81}=[] ∧
    saleEffect 2 {no with message:={no.message with uid:=9}}=[] := by decide
end Trials
end Dogma.Deposit
