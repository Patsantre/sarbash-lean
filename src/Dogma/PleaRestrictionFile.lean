import Dogma.PleaDelivery



set_option autoImplicit false
namespace Dogma.Personal.Plea.Bargain.Signed
open Promise
open Catalogue (Writing Term entitled void)
open Obligations.Surety (DebtorPosition)
structure Ref where
  instrument : Key
  debtor : Person
  creditor : Person
  surety : Person
  words : Descriptor
  date : Moment
  cap : Option Nat
  contract : Text
  foundation : Bond
  deriving DecidableEq, Repr

def ref (x : History) (c : Cover) : Ref :=
  let i := c.guaranty
  ⟨i.id,i.debtor,i.creditor,i.surety,c.words,c.signed,i.totalPaymentLimit,signed x,money x⟩

structure Page where
  target : Ref
  restrictions : List Term
  deriving DecidableEq, Repr

inductive EvidenceFile where
  | pending
  | absent (target : Ref)
  | presented (body : Page) (lender guarantor : Person × Page)
  deriving DecidableEq, Repr

def asText (ts : List Term) : Writing := ⟨true,true,ts⟩

def inspect (x : History) (c : Cover) : EvidenceFile → Option Writing
  | .pending => none
  | .absent t => if t==ref x c then some (asText []) else none
  | .presented z a b =>
    if z.target==ref x c && a==(c.guaranty.creditor,z) && b==(c.guaranty.surety,z)
    then some (asText z.restrictions) else none

def Verified (x : History) (c : Cover) (d : EvidenceFile) (w : Writing) :=
  match d with
  | .pending => False
  | .absent t => t=ref x c ∧ w=asText []
  | .presented z a b => z.target=ref x c ∧ a=(c.guaranty.creditor,z) ∧
      b=(c.guaranty.surety,z) ∧ w=asText z.restrictions

theorem address (x c d w) : inspect x c d=some w ↔ Verified x c d w := by
  cases d <;> simp [inspect,Verified,and_assoc,eq_comm (a:=w)]

def answer (x : History) (c : Cover) (v : View) (d : EvidenceFile)
    (s : DebtorPosition) (a : Nat) :=
  (inspect x c d).bind (fun w => submit x c v w s a)

theorem trial (x c v doc s a r) : answer x c v doc s a=some r ↔
    ∃ w, Verified x c doc w ∧
    ∃ d, recover c (apparent x) x.record.atTime=some d ∧
      a≤entitled v w x.record.terms.articleKey (protection x) s ∧
      context x=true ∧ c.guaranty.route=.solidary ∧ d.instrument≠x.record.terms.priceKey ∧
      d.instrument≠x.record.terms.articleKey ∧
      r=⟨x.record.terms.articleKey,a,entitled v w x.record.terms.articleKey (protection x) s,
        void v w,min d.qty (x.record.terms.price-a)⟩ := by
  simp only [answer,Option.bind_eq_some,address,caseFile]

theorem preserve {x c doc w} (h : Verified x c doc w) (v s a) :
    answer x c v doc s a=submit x c v w s a := by simp [answer,(address ..).mpr h]
theorem foreign (x c v) (z : Page) (l g s a) (m : z.target≠ref x c) :
    answer x c v (.presented z l g) s a=none := by simp [answer,inspect,m]

theorem gap (x c doc w s a) (h : Verified x c doc w)
    (ok : ∃ r, answer x c .combined doc s a=some r) :
    answer x c .clause doc s a=none ↔ Catalogue.limit w x.record.terms.articleKey (protection x)<a := by
  simp only [preserve h] at ok ⊢
  obtain ⟨_,q⟩ := ok
  obtain ⟨d,i,_,g,b,f,t,_⟩ := (caseFile ..).mp q
  constructor
  · intro e
    apply Nat.lt_of_not_le
    intro u
    have k : a≤entitled .clause w x.record.terms.articleKey (protection x) s := u
    have p := (caseFile x c .clause w s a _).mpr ⟨d,i,k,g,b,f,t,rfl⟩
    rw [e] at p
    contradiction
  · intro e
    cases b : submit x c .clause w s a with
    | none => rfl
    | some r =>
      obtain ⟨_,_,u,_⟩ := (caseFile ..).mp b
      exact (Nat.not_le_of_lt e u).elim
end Dogma.Personal.Plea.Bargain.Signed
