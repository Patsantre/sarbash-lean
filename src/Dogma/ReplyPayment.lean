import Dogma.ReplyAmount
import Dogma.SecondarySuretyFlow
import Dogma.SecondaryOpposition


set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement
open Triangle Means.Instant Means.Instant.Presentation

def matter (p : Payment) (es : List Answer) : Series :=
  ⟨p.x.file,es,p.x.demand,p.x.complete⟩


def money (p : Payment) :=
  {p with x:={p.x with file:={p.x.file with history:={p.x.file.history with answer:=none}}}}

def events (p : Payment) (es : List Answer) :=
  seen (p.x.file.history.answer.toList ++ es) p.cut

def independent (p : Payment) (r : Answer) :=
  let ds := p.actual.time :: p.before.map Item.time
  decide (r.uid∉newIds p) && decide (r.time∉ds) &&
    r.what.received.all (fun t => decide (t∉ds)) &&
    linkedTo (matter p []) r

def posted (p : Payment) (es : List Answer) :=
  Triangle.admissible (money p) && Trace.ordered (events p es) &&
    (events p es).all (independent p)

theorem payment (p es) : posted p es=true ↔
    Proper (money p) ∧ Trace.Admissible (events p es) ∧
    ∀ r∈events p es, independent p r=true := by
  simp [posted,Triangle.paid,Trace.ordered_iff,List.all_eq_true,and_assoc]

theorem parties (p es) (h : posted p es=true) :
    p.x.demand.time.earlier p.actual.time=true ∧ p.actual.time.through p.cut=true ∧
    paidToCreditor p=true ∧ Trace.Admissible p.before ∧
    (∀ e∈p.before, p.x.demand.time.earlier e.time=true ∧ e.time.earlier p.actual.time=true ∧
      Qualifies p.x.file.relation.debt e) := by
  obtain ⟨_,g,_,_,u,w,_⟩ := ((payment ..).mp h).1
  obtain ⟨j,k,l,_⟩ := (Warning.paid_iff ..).mp g
  exact ⟨j,k,(direct_iff ..).mpr l,u,w⟩

def admitted (x : Start) (w : Clock) (p : Payment) (es : List Answer) :=
  let a := matter p es
  let c := p.x.branch
  match question x p.x.law w a,opinion p.x.law (current p.x) p.x.demand.time (price w a) c with
  | some .yes,.found r =>
    if decide (c∈choices (current p.x)) && reaches r p.x.demand then some r else none
  | _,_ => none

def Admitted (x : Start) (w : Clock) (p : Payment) (es : List Answer) (r : Result) :=
  let a := matter p es
  question x p.x.law w a=some .yes ∧ (p.x.branch,.found r)∈rows p.x.law w a ∧
    ∃ n,r.maySeek.allows n=true ∧ p.x.demand.what.amount≤n

theorem branch (x w p es r) : admitted x w p es=some r ↔ Admitted x w p es r := by
  let a := matter p es
  let b := current p.x
  let c := p.x.branch
  have k : (c,.found r)∈rows p.x.law w a ↔
      c∈choices b ∧ opinion p.x.law b p.x.demand.time (price w a) c=.found r := by
    rw [available,choices_iff];rfl
  change _ ↔ question x p.x.law w a=some .yes ∧ (c,.found r)∈rows p.x.law w a ∧ _
  rw [k,←canAsk]
  unfold admitted
  change (match question x p.x.law w a,opinion p.x.law b p.x.demand.time (price w a) c with
    | some .yes,.found r => if decide (c∈choices b) && reaches r p.x.demand then some r else none
    | _,_ => none)=_ ↔ _
  cases q : question x p.x.law w a with
  | none => simp
  | some ev =>
    cases ev <;> cases _o : opinion p.x.law b p.x.demand.time (price w a) c <;> simp
    constructor
    · rintro ⟨⟨m,n⟩,rfl⟩;exact ⟨⟨m,rfl⟩,n⟩
    · rintro ⟨⟨m,rfl⟩,n⟩;exact ⟨⟨m,n⟩,rfl⟩

def charge (p : Payment) (r : Result) (n : Nat) : Flow :=
  let used := min p.x.demand.what.amount (min (n-previously p r) p.actual.what.units)
  ⟨n,initial p r,further p,p.actual.what.units,used,n-previously p r-used,p.actual.what.units-used⟩

def balance (x : Start) (w : Clock) (p : Payment) (es : List Answer) (n : Nat) :=
  if posted p es && decide (n≤p.x.file.relation.debt.units) then
    (admitted x w p es).map (fun r => charge p r n)
  else none

theorem book (x w p es n f) :
    balance x w p es n=some f ↔ posted p es=true ∧ n≤p.x.file.relation.debt.units ∧
      ∃ r,Admitted x w p es r ∧ charge p r n=f := by
  by_cases h : n≤p.x.file.relation.debt.units <;> cases k : posted p es <;>
    simp [balance,k,h,Option.map_eq_some',branch]

theorem intact (x w p es n f) (h : balance x w p es n=some f) :
    paidToCreditor p=true ∧ f.price=n ∧ f.paid=p.actual.what.units ∧
    f.used+f.extra=p.actual.what.units ∧ min n (f.old+f.before)+f.used+f.external=n ∧
    f.used≤p.x.demand.what.amount ∧ (f.external=0 ∨ f.extra=0 ∨ f.used=p.x.demand.what.amount) ∧
    ∃ u, Received p.x.file.relation.debt p.actual.time p.before u ∧ u=f.before := by
  obtain ⟨u,_,r,_,rfl⟩ := (book ..).mp h
  refine ⟨(parties _ _ u).2.2.1,rfl,rfl,?_,?_,?_,?_,_,(received_iff ..).mp rfl,rfl⟩ <;>
    simp only [charge,previously] <;> omega

theorem legacyFlow (p r n) (h : r.booked.principalLeft=p.x.demand.what.amount)
    (le : n≤p.x.file.relation.debt.units) : charge p r n=compute p r n := by
  have e : n-previously p r≤p.x.demand.what.amount := by
    unfold previously Triangle.initial
    omega
  simp only [charge,compute,Nat.min_eq_right (show min (n-previously p r) p.actual.what.units ≤
    p.x.demand.what.amount from Nat.le_trans (Nat.min_le_left ..) e)]
end Dogma.Secondary.Correspondence.Settlement
