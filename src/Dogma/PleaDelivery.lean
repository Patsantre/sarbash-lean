import Dogma.PleaCatalogue
import Dogma.ExchangeTime
import Dogma.PromiseScope
import Dogma.Sale




set_option autoImplicit false
namespace Dogma.Personal.Plea.Bargain
open Catalogue Promise
open Obligations.Surety (DebtorPosition)

structure Record where
  terms : Dogma.Sale.Terms
  signatures : Origin.Assembly
  events : List (Item Delivery)
  atTime : Moment
  deriving Repr, DecidableEq

structure Text where
  version : Key
  terms : Dogma.Sale.Terms
  quantity : Nat
  supplyDay : Nat
  dueDay : Nat
  exempt : Bool
  deriving Repr, DecidableEq
structure History where
  record : Record
  supplyDay : Nat
  dueDay : Nat
  exempt : Bool
  quantity : Nat
  seller : Person × Text
  buyer : Person × Text
  deriving Repr, DecidableEq

def signed (x : History) : Text :=
  ⟨x.record.signatures.draft,x.record.terms,x.quantity,x.supplyDay,x.dueDay,x.exempt⟩

def attached (x : History) :=
  x.seller==(x.record.terms.seller,signed x) && x.buyer==(x.record.terms.buyer,signed x)


def skeleton (x : History) : Dogma.Sale.DealFile :=
  ⟨x.record.terms,x.record.signatures,x.record.events,x.record.atTime⟩

def goods (x : History) :=
  {Dogma.Sale.transfer x.record.terms with units:=x.quantity}
def money (x : History) := Dogma.Sale.fee x.record.terms
def delivered (x : History) :=
  volume (goods x) x.record.atTime x.record.events
def earned (x : History) :=
  if delivered x=0 then 0 else if x.quantity=1 then x.record.terms.price else delivered x
def context (x : History) :=
  Dogma.Sale.admitted (skeleton x) && decide (x.record.terms.concluded.day≤x.supplyDay) &&
  decide (x.supplyDay<x.dueDay) && decide (x.dueDay<x.record.atTime.day) &&
  x.record.events.all (fun e => (goods x).direct e && e.time.through x.record.atTime) &&
  attached x && decide (x.quantity=1 ∨ x.quantity=x.record.terms.price) &&
  decide (delivered x≤x.quantity) && decide (earned x≤x.record.terms.price)

def reciprocal (x : History) : ExchangeTime.Exchange :=
  ⟨money x,⟨goods x,[],x.record.atTime,x.record.events,[],false,false⟩,[],some x.supplyDay,
    x.supplyDay,true,true,false,true,if x.exempt then .excluded else .ordinary⟩
def protection (x : History) :=
  if ExchangeTime.available .explanation (reciprocal x)
    then ExchangeTime.limit .with328 (reciprocal x) .stop else 0

theorem exercise (x : History) (n : Nat) (h : 0<n) :
    n≤protection x ↔ ExchangeTime.may .with328 .explanation (reciprocal x) .stop n=true := by
  unfold protection ExchangeTime.may
  cases ExchangeTime.available .explanation (reciprocal x) <;> simp [h,Nat.ne_of_gt h]

theorem reduced (x : History) (h : context x=true) :
    protection x=(if x.exempt then 0 else x.record.terms.price-earned x) := by
  simp only [context,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨s,_,a,b,_,_,kind,low,_⟩ := h
  have k := (Dogma.Sale.admission ..).mp s
  have neq := k.2.2.2.1
  have tr := (Trace.ordered_iff ..).mpr k.2.2.2.2.2.2.1
  simp only [skeleton] at neq tr
  have d := Nat.lt_trans a b
  have different := Ne.symm neq
  unfold delivered at low
  unfold goods at low
  cases ex : x.exempt <;>
    simp [protection,reciprocal,ExchangeTime.available,ExchangeTime.joined,ExchangeTime.due,
      DefaultTime.openDebt,ExchangeTime.limit,ExchangeTime.received,ex,tr,d,money,
      Dogma.Sale.fee,goods,Dogma.Sale.transfer,different,earned,delivered] at low ⊢ <;>
    repeat' first | omega | split

def apparent (x : History) : DebtBalance :=
  let p := x.record.terms
  ⟨⟨money x,p.concluded,some ⟨x.dueDay+1,0⟩⟩,money x,p.currency,p.price,.principal⟩

structure Report where
  basis : Key
  pleaded : Nat
  right : Nat
  termVoid : Bool
  left : Nat
  deriving Repr, DecidableEq

def submit (x : History) (c : Cover) (v : View) (w : Writing) (s : DebtorPosition)
    (amountAsked : Nat) : Option Report := do
  let p := x.record.terms
  let demand ← recover c (apparent x) x.record.atTime
  let n ← oppose v w p.articleKey (protection x) s amountAsked
  if context x && c.guaranty.route==.solidary && demand.instrument != p.priceKey &&
      demand.instrument != p.articleKey then
    some ⟨p.articleKey,n,entitled v w p.articleKey (protection x) s,void v w,
      min demand.qty (p.price-n)⟩
  else none

theorem caseFile (x c v w s a r) : submit x c v w s a=some r ↔
    ∃ d, recover c (apparent x) x.record.atTime=some d ∧
      a≤entitled v w x.record.terms.articleKey (protection x) s ∧
      context x=true ∧ c.guaranty.route=.solidary ∧ d.instrument≠x.record.terms.priceKey ∧
      d.instrument≠x.record.terms.articleKey ∧
      r=⟨x.record.terms.articleKey,a,entitled v w x.record.terms.articleKey (protection x) s,
        void v w,min d.qty (x.record.terms.price-a)⟩ := by
  have op (n) : oppose v w x.record.terms.articleKey (protection x) s a=some n ↔
      a≤entitled v w x.record.terms.articleKey (protection x) s ∧ a=n := by simp [oppose]
  have gate (p : Bool) (q : Report) : (if p then some q else none)=some r ↔
      p=true ∧ r=q := by cases p <;> simp [eq_comm]
  simp only [submit,bind,Option.bind_eq_some,op,gate]
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  constructor
  · rintro ⟨d,k,n,b,rfl,g⟩;exact ⟨d,k,b,g⟩
  rintro ⟨d,k,b,g⟩;exact ⟨d,k,_,b,rfl,g⟩

theorem posture (x c v w s s' a) : submit x c v w s a=submit x c v w s' a := rfl

theorem ready (x c w s a) (h : context x=true) (e : x.exempt=false)
    (k : c.guaranty.route=.solidary)
    (d) (u : recover c (apparent x) x.record.atTime=some d)
    (p : d.instrument≠x.record.terms.priceKey) (f : d.instrument≠x.record.terms.articleKey) :
    (∃ r, submit x c .combined w s a=some r) ↔ a+earned x ≤ x.record.terms.price := by
  have z := reduced x h
  have b := of_decide_eq_true (show decide (earned x≤x.record.terms.price)=true from
    (Bool.and_eq_true _ _).mp h |>.2)
  simp only [caseFile,restored,z,e,if_false,Bool.false_eq_true]
  constructor
  · rintro ⟨_,_,_,g,_⟩;omega
  intro le
  exact ⟨_,d,u,by omega,h,k,p,f,rfl⟩

theorem inFull (x c w s r) (h : submit x c .combined w s (protection x)=some r)
    (e : x.exempt=false) : ∃ d, recover c (apparent x) x.record.atTime=some d ∧
    r.right+earned x=x.record.terms.price ∧ r.pleaded=r.right ∧
    r.left=min d.qty (earned x) := by
  obtain ⟨d,u,_,g,_,_,_,rfl⟩ := (caseFile ..).mp h
  have z := reduced x g
  have a := of_decide_eq_true (show decide (earned x≤x.record.terms.price)=true from
    (Bool.and_eq_true _ _).mp g |>.2)
  refine ⟨d,u,?_⟩
  simp [restored,z,e];omega

end Dogma.Personal.Plea.Bargain
