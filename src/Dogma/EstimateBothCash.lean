import Dogma.GuaranteeTwoReceipts
import Dogma.GuaranteeAssignee





set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth
open Match (MainEntry SideEntry recorded)
open End.Accord (text money paid atIssue)
open Review (arrived point)

structure Plan where
  base : Match.Two.File
  main : MainEntry
  side : SideEntry

  identified : Moment

def Plan.first (p : Plan) := p.base.request.before
def Plan.change (p : Plan) := p.side.change.edge.stamp
def Plan.next (p : Plan) := p.side.change.edge.next
def Plan.parties (p : Plan) := (text p.base.x).parties
def Plan.rights (p : Plan) : Assignee.File :=
  ⟨text p.base.x,p.base.x.dispatch.assignment,[p.main],[p.side],some ⟨p.base.x.dispatch⟩⟩

def redirect (b : Person) (a : Item Dogma.Delivery) :=
  {a with what:={a.what with recipient:=b}}
def post (b : Person) (e : Item Ledger.Payment) :=
  {e with what:={e.what with beneficiary:=b}}
def applyAs (b : Person) (f : Call.Request) :=
  {f with main:={f.main with fromParty:=b}}



def alternative (p : Plan) (f : Call.Request) (e : Item Ledger.Payment) (u : Call.Time) :=
  let x := p.base.x
  Assignee.settle p.rights (Cost.Audit.folder x p.base.documents f u)
    (applyAs p.next f) (post p.next e) x.cut

def passage (p : Plan) (f : Call.Request) (e : Item Ledger.Payment) :=
  (arrived f).any fun u =>
    alternative p f e u == some (p.next,p.base.x.limit-e.what.units,
      f.requested-e.what.units,e.what.units)

def Passage (p : Plan) (f : Call.Request) (e : Item Ledger.Payment) :=
  ∃ u, arrived f=some u ∧
    alternative p f e u=some (p.next,p.base.x.limit-e.what.units,
      f.requested-e.what.units,e.what.units)

theorem passage_iff (p f e) : passage p f e=true ↔ Passage p f e := by
  cases h : arrived f <;> simp [Passage,passage,h,Option.any]

def keys (p : Plan) :=
  p.main.change.id :: p.side.change.id :: (p.base.given.map Item.uid ++
    (money p.base.x).map Item.uid ++ p.base.x.requests.map (fun f => f.main.demand))

def admissible (p : Plan) :=
  let d := p.base
  let g := text d.x
  p.first.earlier g.issued && (atIssue d.x).earlier p.change &&
    p.identified.through p.change && p.main.change.edge==p.side.change.edge &&
    p.side.change.edge.origin==p.parties.named && p.next != p.parties.named &&
    recorded g p.change d.x.dispatch.assignment [p.main] [p.side] &&
    EventKeys.distinct (keys p) &&
    d.given.all (fun a => p.change.earlier a.time) &&
    d.x.requests.length==1 && (money d.x).length==1 &&
    d.x.requests.all (fun f => (money d.x).all (passage p f))

def Admissible (p : Plan) :=
  let d := p.base
  let g := text d.x
  p.first.earlier g.issued=true ∧ (atIssue d.x).earlier p.change=true ∧
    p.identified.through p.change=true ∧ p.main.change.edge=p.side.change.edge ∧
    p.side.change.edge.origin=p.parties.named ∧ p.next≠p.parties.named ∧
    recorded g p.change d.x.dispatch.assignment [p.main] [p.side]=true ∧
    EventKeys.Unique (keys p) ∧
    (∀ a ∈ d.given, p.change.earlier a.time=true) ∧
    d.x.requests.length=1 ∧ (money d.x).length=1 ∧
    ∀ f ∈ d.x.requests, ∀ e ∈ money d.x, Passage p f e

theorem admissible_iff (p) : admissible p=true ↔ Admissible p := by
  simp only [admissible,Admissible,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    EventKeys.distinct_iff,List.all_eq_true,passage_iff,and_assoc]



def cash (p : Plan) :=
  if admissible p then Match.Two.risk p.base else none

def Cash (p : Plan) (z : Match.Two.Amounts) :=
  let d := p.base
  Admissible p ∧ Match.Two.checked d=true ∧ Cost.Audit.Checked .demand d.x d.documents ∧
    Cost.ProperFile d.x d.pact d.currency ∧
    ((d.pact.term=.insurance ∧ z.claim=0) ∨ (d.pact.term≠.insurance ∧ z.claim=paid d.x)) ∧
    z.together=Match.Two.total d+paid d.x ∧ z.gap=z.claim-(d.initial-Match.Two.total d) ∧
    z.retained=paid d.x-z.claim

theorem cash_iff (p z) : cash p=some z ↔ Cash p z := by
  unfold cash Cash
  split
  · rename_i h
    simp only [← admissible_iff,h,true_and,Match.Two.answer]
  · rename_i h
    simp [← admissible_iff,h]

theorem twoRecipients (p z) (ok : cash p=some z) (a : Item Dogma.Delivery)
    (e : Item Ledger.Payment) (ma : a ∈ p.base.given) (me : e ∈ money p.base.x) :
    let b := {p.base.debt with creditor:=p.next}
    a.what.giver=p.parties.principal ∧
    a.what.recipient=p.parties.named ∧ e.what.beneficiary=p.parties.named ∧
    e.what.guarantor=p.parties.guarantor ∧ e.what.received=true ∧
    Qualifies b (redirect p.next a) ∧ (post p.next e).what.beneficiary=p.next ∧
    (post p.next e).what.guarantor=p.parties.guarantor ∧
    (post p.next e).what.units=e.what.units ∧ (redirect p.next a).what.units=a.what.units ∧
    p.next≠p.parties.named ∧ p.change.earlier a.time=true ∧ a.time.earlier e.time=true := by
  obtain ⟨h,k,_⟩ := (cash_iff ..).mp ok
  obtain ⟨i,_,_,_,_,_,r,_⟩ := (Match.Two.histories ..).mp k
  obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := (links ..).mp i
  obtain ⟨g,u,v,w,l,t⟩ := Match.Two.both _ _ _ k ma me
  obtain ⟨⟨j,q,⟨a₁,_,a₂,a₃,_⟩,n⟩,_⟩ := r a ma
  obtain ⟨_,_,_,_,_,ne,_,_,after,_⟩ := h
  exact ⟨g,u.trans b,v.trans (u.trans b),w,l,
    ⟨j,q,⟨a₁,rfl,a₂,a₃,rfl⟩,n⟩,rfl,w,rfl,rfl,ne,after a ma,t⟩



theorem successor (p z) (h : cash p=some z) (f : Call.Request) (e : Item Ledger.Payment)
    (mf : f ∈ p.base.x.requests) (me : e ∈ money p.base.x) :
    p.main.right=(text p.base.x).secured ∧ p.main.debtor=p.parties.principal ∧
    p.main.change.edge=p.side.change.edge ∧
    Match.authorized (text p.base.x) p.base.x.dispatch.assignment p.side=true ∧
    ∃ u, arrived f=some u ∧
      Assignee.beneficiary p.rights (post p.next e)=p.next ∧
      Unified.Conditions
        (Assignee.current p.rights (Cost.Audit.folder p.base.x p.base.documents f u) (post p.next e))
        (applyAs p.next f) (post p.next e) p.base.x.cut := by
  obtain ⟨_,_,_,same,_,_,rc,_,_,_,_,ok⟩ := ((cash_iff ..).mp h).1
  obtain ⟨main,side,_⟩ := (Match.recorded_iff ..).mp rc
  obtain ⟨l,d⟩ := main p.main (List.mem_cons_self ..)
  obtain ⟨u,t,a⟩ := ok f mf e me
  obtain ⟨_,_,_,owner,_,terms,_⟩ := (Assignee.settled_iff ..).mp a
  exact ⟨l,d,same,side p.side (List.mem_cons_self ..),u,t,owner,terms⟩



theorem samePerformance (p z) (ok : cash p=some z) :
    volume {p.base.debt with creditor:=p.next} p.base.x.cut
      (p.base.given.map (redirect p.next))=Match.Two.total p.base := by
  have src := ((Match.Two.histories ..).mp ((cash_iff ..).mp ok).2.1).2.2.2.2.2.2.1
  have go (xs : List (Item Dogma.Delivery)) (sub : ∀ a ∈ xs, a ∈ p.base.given) :
      volume {p.base.debt with creditor:=p.next} p.base.x.cut (xs.map (redirect p.next))=
        volume p.base.debt p.base.x.cut xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨q,t,_⟩ := src a (sub a (List.mem_cons_self ..))
      have moved : Qualifies {p.base.debt with creditor:=p.next} (redirect p.next a) :=
        ⟨q.1,q.2.1,⟨q.2.2.1.1,rfl,q.2.2.1.2.2.1,q.2.2.1.2.2.2.1,rfl⟩,q.2.2.2⟩
      have tail := ih fun e m => sub e (List.mem_cons_of_mem _ m)
      have atCut : (redirect p.next a).time.through p.base.x.cut=true := t
      simp only [List.map_cons,volume,atCut,t,direct_iff,q,moved,and_self,if_true,tail]
      rfl
  exact go _ fun _ a => a



theorem sameDisbursement (p z) (ok : cash p=some z) :
    ∃ f ∈ p.base.x.requests, ∃ e ∈ money p.base.x,
      e.what.units=paid p.base.x ∧ e.what.guarantor=p.parties.guarantor ∧
      e.what.beneficiary=p.parties.named ∧ e.what.received=true ∧
      ((p.base.pact.term=.insurance ∧ z.claim=0) ∨
        (p.base.pact.term≠.insurance ∧ z.claim=e.what.units)) ∧
      ∃ u, arrived f=some u ∧
        let x := Assignee.current p.rights (Cost.Audit.folder p.base.x p.base.documents f u)
          (post p.next e)
        x.base.parties.named=p.next ∧ x.base.parties.guarantor=p.parties.guarantor ∧
        Recourse.approvedPayment .internal x.base x.terms (applyAs p.next f) (post p.next e)
          p.base.x.cut [] true x.payable=(true,paid p.base.x) := by
  obtain ⟨ad,k,_,_,term,_⟩ := (cash_iff ..).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,one,single,_⟩ := ad
  have singleton {α : Type} (xs : List α) (h : xs.length=1) : ∃ a, xs=[a] := by
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases xs with
      | nil => exact ⟨a,rfl⟩
      | cons => simp at h
  obtain ⟨e,m⟩ := singleton _ single
  obtain ⟨f,n⟩ := singleton _ one
  have mf : f ∈ p.base.x.requests := by rw [n]; exact List.mem_cons_self ..
  have me : e ∈ money p.base.x := by rw [m]; exact List.mem_cons_self ..
  obtain ⟨_,_,_,_,u,arr,who,cond⟩ := successor _ _ ok f e mf me
  have allowed := ((Match.Two.histories ..).mp k).2.2.2.2.2.2.2.1 e me
  have sum : paid p.base.x=e.what.units := by simp [paid,m,Ledger.total,allowed]
  have app : Ledger.applyTo (text p.base.x) e.what.call p.base.x.cut e=true := by
    simp [Ledger.applyTo,allowed]
  obtain ⟨_,bank,person,_,got,_⟩ := (Ledger.post_iff ..).mp app
  rw [sum] at term
  refine ⟨f,mf,e,me,sum.symm,bank,person,got,term,u,arr,who,rfl,?_⟩
  rw [sum]
  exact (Unified.settles _ _ _ _ cond).2

end Dogma.Guarantee.EstimateBoth
