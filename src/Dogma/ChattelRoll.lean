import Dogma.ChattelTrials
import Dogma.ReplacementTerms



set_option autoImplicit false
namespace Dogma.Redress.Chattel.Roll
open Replacement

def applicants (f : File) (xs : List Claim) := xs.filter (live f)
theorem included (f xs x) : x ∈ applicants f xs ↔ x ∈ xs ∧ Right f x := by
  simp [applicants,List.mem_filter,live_iff]

theorem decided (v k f xs x h r w) (j : order v k f xs x h r=some w) :
    x.individual=true ∧ x ∈ applicants f xs ∧ Chosen k (applicants f xs) x w ∧
    (∀ y ∈ applicants f xs, y.defaulted=true ∧ dateAllowed .mature f y=true) := by
  obtain ⟨_,_,dates,_,_,_,_,_,_,m,l,u⟩ := (order_iff ..).mp j
  have i := l.2.2.2.2.2.2.1
  refine ⟨i,(included ..).mpr ⟨m,l⟩,(byClaim_iff ..).mp u,?_⟩
  intro y hy
  obtain ⟨b,c⟩ := (included ..).mp hy
  have a := c.2.2.2.2.2.2.2.2
  exact ⟨a,dates y b c⟩

structure Case where
  f : File
  claims : List Claim
  right : Claim
  place : Holding
  request : Request
  priority : ProofState
  control : Control
  incident : Incident
  loss : Loss
  harm : Harm
  liable : Bool
  tape : List (Item Delivery)

def events (c : Case) := c.tape.filter fun e => e.time.through c.f.cut
def given (c : Case) := volume c.right.debt c.f.cut (events c)
def amounts (c : Case) := (events c).filter (fun e => c.loss.atTime.through e.time)
def paid (c : Case) := volume (newDuty c.incident c.loss) c.f.cut (amounts c)

def fits (c : Case) (e : Item Delivery) :=
  (c.right.debt.direct e && c.incident.event.earlier e.time) ||
    ((newDuty c.incident c.loss).direct e && c.loss.atTime.through e.time)



def matched (c : Case) :=
  let s := c.request.suit
  s.obligation==c.right.debt && s.due==c.right.due && c.request.terms==c.right.terms &&
    s.closed.all (c.f.cut.earlier ·) &&
    s.completed.all fun t => !t.through c.f.cut || (given c==1 &&
       (events c).any (fun a => a.time==t && c.right.debt.direct a && a.what.units==1))

theorem matched_iff (c : Case) : matched c=true ↔
    c.request.suit.obligation=c.right.debt ∧ c.request.suit.due=c.right.due ∧
    c.request.terms=c.right.terms ∧
    (∀ t, c.request.suit.closed=some t → c.f.cut.earlier t=true) ∧
    ∀ t, c.request.suit.completed=some t → t.through c.f.cut=true →
      given c=1 ∧ ∃ a ∈ events c, a.time=t ∧ Qualifies c.right.debt a ∧ a.what.units=1 := by
  cases a : c.request.suit.closed <;> cases b : c.request.suit.completed <;>
    simp [matched,Option.all,a,b,List.any_eq_true,direct_iff,and_assoc]
  all_goals
    rename_i t
    cases k : t.through c.f.cut <;> simp [k]





def compatible (c : Case) (e : Election) :=
  let x := c.right
  regular c.f c.claims && decide (x ∈ c.claims) && live c.f x && dateAllowed .mature c.f x &&
  c.incident.debt==x.debt && c.incident.kind==Breach.missing &&
  x.due.through c.incident.event && c.incident.event.through c.f.cut &&
  c.loss.id != x.debt.key && relevant c.incident c.f.cut c.loss &&
  Trace.ordered (events c) && (events c).all (fits c) && decide (given c ≤ 1) &&
  (c.harm==Harm.independent || paid c==0 || (e==Election.value && given c==0)) && matched c

def award (c : Case) (e : Election) :=
  if e=.delivery ∧ given c=0 then
    order c.control c.priority c.f c.claims c.right c.place c.request
  else none
def due (c : Case) (e : Election) :=
  let g := compensate e (given c != 0) c.harm c.right c.incident c.f.cut c.loss c.liable
  g.map fun b => balance b c.f.cut (amounts c)

def resolve (c : Case) (e : Election) :=
  if compatible c e then some (award c e,due c e) else none

theorem answers (c e w n) : resolve c e=some (w,n) ↔
    compatible c e=true ∧ award c e=w ∧ due c e=n := by
  cases h : compatible c e <;> simp [resolve,h]

theorem entered (c e why n) (g : resolve c e=some (some why,n)) :
    e=.delivery ∧ given c=0 ∧ c.right.individual=true ∧
    Chosen c.priority (applicants c.f c.claims) c.right why := by
  have y := ((answers ..).mp g).2.1
  unfold award at y
  split at y
  · rename_i ok
    have b := decided _ _ _ _ _ _ _ _ y
    exact ⟨ok.1,ok.2,b.1,b.2.2.1⟩
  · contradiction

theorem account (c e w n) (g : resolve c e=some (w,some n)) :
    (c.harm=.independent ∨ e=.value ∧ given c=0) ∧
    c.liable=true ∧ Balances c.loss.units (paid c) n := by
  have j := ((answers ..).mp g).2.2
  simp only [due,Option.map_eq_some'] at j
  obtain ⟨b,h,k⟩ := j
  obtain ⟨_,_,_,_,_,p,_,q,_,rfl⟩ := (money ..).mp h
  exact ⟨by simpa using p,q,(settle_iff ..).mp k⟩

theorem onlyDifferent (c e why n) (g : resolve c e=some (some why,some n)) :
    c.harm=.independent := by
  have h := (account _ _ _ _ g).1
  rw [(entered _ _ _ _ g).1] at h
  simpa using h

theorem valueOnly (c e w n) (h : c.harm=.value) (g : resolve c e=some (w,some n)) :
    w=none ∧ e=.value ∧ given c=0 ∧ n.credited+n.openAmount=c.loss.units := by
  have b := account _ _ _ _ g
  have u := b.1.resolve_left (by simp [h])
  have z := ((answers ..).mp g).2.1
  simp [award,u.1] at z
  exact ⟨z.symm,u.1,u.2,b.2.2.1⟩

theorem delivered (c e w n) (h : resolve c e=some (w,n)) (t : Moment)
    (p : c.request.suit.completed=some t) (u : t.through c.f.cut=true) :
    given c=1 ∧ (∃ a ∈ events c, a.time=t ∧ Qualifies c.right.debt a ∧ a.what.units=1) ∧
    w=none ∧ (c.harm=.value → n=none) := by
  have l := ((answers ..).mp h).1
  unfold compatible at l
  have q := (matched_iff c).mp (Bool.and_eq_true _ _ |>.mp l).2
  obtain ⟨z,r⟩ := q.2.2.2.2 t p u
  refine ⟨z,r,?_,?_⟩
  · have s := ((answers ..).mp h).2.1
    simpa [award,z] using s.symm
  intro k
  cases n with
  | none => rfl
  | some o =>
    have f := (valueOnly c e w o k h).2.2.1
    omega

theorem separateReceipt (c : Case) (e : Election) (h : compatible c e=true)
    (m : Item Delivery) :
    ¬ (Qualifies c.right.debt m ∧ Qualifies (newDuty c.incident c.loss) m) := by
  simp only [compatible,Bool.and_eq_true,bne_iff_ne,and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,k,_⟩ := h
  exact fun ⟨a,b⟩ => k (b.2.1.symm.trans a.2.1)

end Dogma.Redress.Chattel.Roll
