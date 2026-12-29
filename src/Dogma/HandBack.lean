import Dogma.SaleStages



set_option autoImplicit false
namespace Dogma.Sale.Signed.HandBack

structure Release where
  pledgeID : Key
  thing : Key
  holder : Person
  deriving Repr, DecidableEq

structure File where
  drafts : List Draft
  record : EndFile
  releases : List (Item Release)
  complete : Bool

def seen (f : File) : EndFile :=
  {f.record with acts:=f.record.acts.filter fun w => w.time.through f.record.cutoff}
def notes (f : File) := f.releases.filter fun a => a.time.through f.record.cutoff

def link (p : Item ActionOnAsset) (n : Item Release) :=
  n.deal==p.deal && n.what.pledgeID==p.uid && n.what.thing==p.what.thing &&
    n.what.holder==p.what.counterparty && p.time.earlier n.time

theorem link_iff (p n) : link p n=true ↔
    n.deal=p.deal ∧ n.what.pledgeID=p.uid ∧ n.what.thing=p.what.thing ∧
    n.what.holder=p.what.counterparty ∧ p.time.earlier n.time=true := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,and_assoc]



def items (d : DealFile) :=
  d.events.filter fun x => x.what.object==.thing d.terms.thing

def single (d : DealFile) :=
  volume (transfer d.terms) d.atTime d.events==1 &&
  match items d with
  | [x] => (transfer d.terms).direct x && x.what.units==1
  | _ => false

theorem single_iff (d : DealFile) : single d=true ↔
    Received (transfer d.terms) d.atTime d.events 1 ∧
      ∃ x, items d=[x] ∧ Qualifies (transfer d.terms) x ∧ x.what.units=1 := by
  cases h : items d with
  | nil => simp [single,h]
  | cons x xs =>
    cases xs <;> simp [single,h,direct_iff,received_iff]

def admissible (d : EndFile) (ns : List (Item Release)) :=
  let s := d.sale.terms
  single d.sale &&
  d.acts.all (fun x => givingBack s x || (burden s x && beforeHandback d x.time)) &&
  decide ((d.acts.filter (givingBack s)).length ≤ 1) &&
  decide ((d.acts.filter (burden s)).length ≤ 1) &&
  decide (ns.length ≤ 1) &&
  ns.all (fun n =>
    n.uid != s.origin && n.uid != d.termination.uid && d.sale.events.all (fun a => n.uid != a.uid) &&
    d.acts.all (fun a => n.uid != a.uid && n.time != a.time) &&
    d.acts.any (fun p => burden s p && link p n))

inductive AtReturn where
  | waiting | unclear | free | impaired
  deriving Repr, DecidableEq

def lifted (d : EndFile) (ns : List (Item Release)) :=
  ns.any fun n => d.acts.any fun h => givingBack d.sale.terms h && n.time.earlier h.time

def condition (d : EndFile) (ns : List (Item Release)) (full bad : Bool) :=
  if pending d then AtReturn.waiting
  else if !bad || lifted d ns then .free
  else if full then .impaired else .unclear

def decideFile (f : File) : Option (Exit × AtReturn) := do
  let d := seen f
  let ns := notes f
  if !(admissible d ns) then none else
  let .ended _ y true ← examine f.drafts d Faith.writer | none
  return (y,condition d ns f.complete y.badPledge)

theorem answer_iff (f y c) : decideFile f=some (y,c) ↔
    admissible (seen f) (notes f)=true ∧
    (∃ a, examine f.drafts (seen f) Faith.writer=some (.ended a y true)) ∧
    condition (seen f) (notes f) f.complete y.badPledge=c := by
  cases t : admissible (seen f) (notes f) <;> cases m : examine f.drafts (seen f) Faith.writer <;>
    simp [decideFile,t,m,bind,Option.bind,pure]
  rename_i q
  cases q with
  | prior a => simp
  | ended a z b =>
    cases b <;> simp
    exact fun h => by rw [h]

theorem sole_transfer {f y c} (h : decideFile f=some (y,c)) :
    (∃ x, items f.record.sale=[x] ∧ Qualifies (transfer f.record.sale.terms) x ∧
      x.what.units=1) ∧
    (∀ a, read f.drafts f.record.sale=some a →
      a.article.openAmount=0 ∧ a.article.extra=0 ∧ a.owner=f.record.sale.terms.buyer) := by
  have e := ((answer_iff ..).mp h).1
  simp only [admissible,Bool.and_eq_true] at e
  have z : single f.record.sale=true := e.1.1.1.1.1
  obtain ⟨r,x⟩ := (single_iff ..).mp z
  refine ⟨x,?_⟩
  intro a k
  have t := (sale_iff ..).mpr ((read_iff ..).mp k).2
  have v := (received_iff ..).mpr r
  unfold run at t
  split at t <;> try contradiction
  cases t
  simp only [balance,v]
  exact ⟨rfl,rfl,rfl⟩

def InTime (d : EndFile) (ns : List (Item Release)) : Prop :=
  ∃ n ∈ ns, ∃ h ∈ d.acts, Delivered d.sale.terms h ∧ n.time.earlier h.time=true

theorem atHandback (d ns full bad) :
    condition d ns full bad=.impaired ↔
      ¬StillDue d ∧ bad=true ∧ ¬InTime d ns ∧ full=true := by
  have t : lifted d ns=true ↔ InTime d ns := by
    simp only [InTime,lifted,List.any_eq_true,Bool.and_eq_true,back_iff]
  rw [←t,←due_iff]
  cases h : pending d <;> cases k : lifted d ns <;> cases full <;> cases bad <;>
    simp [condition,h,k]

theorem impairment {f y c} (h : decideFile f=some (y,c)) :
    c=.impaired ↔
      ¬StillDue (seen f) ∧
      (∃ w ∈ (seen f).acts, burden (seen f).sale.terms w=true ∧
        w.time.through (seen f).cutoff=true ∧ beforeHandback (seen f) w.time=true ∧
        w.what.counterparty≠(seen f).sale.terms.buyer ∧
        w.what.counterparty≠(seen f).sale.terms.seller) ∧
      ¬InTime (seen f) (notes f) ∧ f.complete=true := by
  obtain ⟨_,⟨a,g⟩,t⟩ := (answer_iff ..).mp h
  rw [←t,atHandback,third g]

theorem owner_before {f y c} (h : decideFile f=some (y,c)) (p : StillDue (seen f)) :
    y.owner=f.record.sale.terms.buyer ∧ y.outstanding=some (obligation (seen f)) ∧
    c=.waiting := by
  obtain ⟨_,⟨a,g⟩,t⟩ := (answer_iff ..).mp h
  have e := (inForce g).2.2.2
  have v := (due_iff _).mpr p
  rw [←t]
  unfold assess at e
  cases z : run (seen f).sale <;> simp [z,bind,Option.bind,v] at e
  rw [←e.2]
  exact ⟨rfl,rfl,by simp [condition,v]⟩
end Dogma.Sale.Signed.HandBack
