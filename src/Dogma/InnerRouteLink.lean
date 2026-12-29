import Dogma.GuaranteeExchangeFacts
import Dogma.GuaranteeScrutiny



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.InnerRoute
open Inside
open Review (arrived point)

def demand (f : Call.Request) : Demand :=
  ⟨f.main.guarantee, f.main.fromParty, f.main.toParty, f.subject, f.ground, f.requested⟩



def relates (k : Key) (x : File) : Bool :=
  let g := text x
  let f := x.request
  k == g.secured && called g (demand f) &&
    Ledger.applyTo g f.main.demand x.cut x.paid && x.paid.uid != f.main.demand &&
    g.issued.through (point f.main.sent) &&
    (arrived f).any (fun u => (point f.main.sent).through (point u) &&
      (point u).earlier x.paid.time)

def Identified (k : Key) (x : File) : Prop :=
  let g := text x
  let f := x.request
  let e := x.paid
  k = g.secured ∧ f.main.guarantee = g.id ∧ f.main.fromParty = g.parties.named ∧
  f.main.toParty = g.parties.guarantor ∧ f.subject = g.object ∧
  f.ground = g.trigger ∧ 0 < f.requested ∧
  e.deal = g.id ∧ e.what.guarantor = g.parties.guarantor ∧
  e.what.beneficiary = g.parties.named ∧ e.what.asset = g.object ∧
  e.what.received = true ∧ g.issued.through e.time = true ∧ e.time.through x.cut = true ∧
  e.what.call = f.main.demand ∧ 0 < e.what.units ∧ e.uid ≠ f.main.demand ∧
  g.issued.through (point f.main.sent) = true ∧
  ∃ u, arrived f = some u ∧ (point f.main.sent).through (point u) = true ∧
    (point u).earlier e.time = true

theorem relates_iff (k x) : relates k x = true ↔ Identified k x := by
  cases h : arrived x.request <;>
    simp [Identified, relates, called_iff, demand, Ledger.post_iff, h, Option.any, and_assoc]

theorem independent (k x ch xs gs) :
    relates k {x with request := {x.request with main :=
      {x.request.main with channel := ch, annexes := xs}}, grants := gs} = relates k x := rfl

def route (x : File) : Bool :=
  (rule x).channels.all (fun cs => decide (x.request.main.channel ∈ cs))

def Allowed (x : File) : Prop :=
  ∀ cs, (rule x).channels = some cs → x.request.main.channel ∈ cs

theorem route_iff (x) : route x = true ↔ Allowed x := by
  cases h : (rule x).channels <;> simp [route, Allowed, h, Option.all]

def filed (x : File) := Call.Bundle.time (rule x) x.request


theorem submitted_iff {k x} (h : Identified k x) :
    Review.submitted (text x) (rule x) x.request (filed x) = true ↔
    x.request.additions = [] ∧ x.request.main.inventoryKnown = true ∧
    Allowed x ∧ Call.By (rule x) (text x).last (filed x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sent,u,got,seq,_⟩ := h
  rw [Review.submitted_iff]
  have eq : filed x = Call.chosen (rule x) x.request.main.sent u := by
    simp [filed, Call.Bundle.time, got]
  exact ⟨fun ⟨a,b,c,_,_,d⟩ => ⟨a,b,c,d⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,sent,⟨u,got,seq,eq⟩,d⟩⟩



theorem linked_iff {k x} (h : Identified k x) :
    linked (text x) (rule x) x.request x.paid x.cut = true ↔
    x.request.additions = [] ∧ x.request.main.inventoryKnown = true ∧
    Allowed x ∧ Call.By (rule x) (text x).last (filed x) := by
  rw [← submitted_iff h, Recourse.linked_iff]
  obtain ⟨_,id,b,g,a,t,n,d,i,j,o,r,s,c,m,p,_,_,u,got,_,before⟩ := h
  have eq : filed x = Call.chosen (rule x) x.request.main.sent u := by
    simp [filed, Call.Bundle.time, got]
  rw [eq]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,v,w,f,_⟩
    have z := Option.some.inj (w.symm.trans got)
    subst v
    exact f
  · exact fun f => ⟨(Ledger.post_iff ..).mpr ⟨d,i,j,o,r,s,c,m,p⟩,
      id,b,g,a,t,n,p,u,got,f,before⟩

end Dogma.Guarantee.Recourse.InnerRoute
