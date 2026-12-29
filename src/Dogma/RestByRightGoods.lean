import Dogma.RestByRightTitle





set_option autoImplicit false
namespace Dogma.Substitute.Receipt.RestByRight
open Cession (Right Share)
open Property (Book)

structure Hand where
  trace : Arrival
  owner : Person
  vesting : Option Title
  deriving Repr, DecidableEq

structure History where
  pact : Pact
  library : List Pact
  votes : List Origin.Consent
  deed : Option Deed
  hands : List Hand
  deriving Repr, DecidableEq

def gathering (h : History) : Origin.Assembly :=
  ⟨h.pact.giver,h.pact.receiver,[],h.pact.key,h.votes⟩

def Pact.item (p : Pact) (k : Key) : Terms :=
  ⟨p.key,p.debt,p.giver,p.receiver,p.date,true,p.purpose,.thing k,1,true⟩

def Hand.event (u : Hand) (p : Pact) (k : Key) : Episode :=
  ⟨p.item k,u.trace.agreement,u.trace.receipt,true,u.vesting⟩

def objectOf (u : Hand) := u.trace.receipt.what.object

def entries (h : History) (k : Key) :=
  h.hands.filter (fun u => objectOf u == .thing k)


def stamp (b : Bond) (h : History) (k : Key) : Option Moment :=
  match entries h k with
  | [u] => do
    let e ← u.vesting
    if u.owner == b.debtor && matchesReceipt u.trace &&
        u.trace.receipt.time.through e.whenAt && given b (u.event h.pact k) e.whenAt
    then some e.whenAt else none
  | _ => none

def Conveyed (b : Bond) (h : History) (k : Key) (d : Moment) :=
  ∃ u e, entries h k = [u] ∧ u.vesting = some e ∧ u.owner = b.debtor ∧
    matchesReceipt u.trace = true ∧ u.trace.receipt.time.through e.whenAt = true ∧
    Given b (u.event h.pact k) e.whenAt ∧ e.whenAt = d

theorem stamp_iff (b h k d) : stamp b h k = some d ↔ Conveyed b h k d := by
  unfold stamp Conveyed
  cases entries h k with
  | nil => simp
  | cons u us =>
    cases us with
    | cons => simp
    | nil =>
      cases e : u.vesting <;> simp [e,given_iff,and_assoc]

theorem ownership {b h k d} (g : Conveyed b h k d) :
    ∃ u ∈ h.hands, u.owner = b.debtor ∧ objectOf u = .thing k ∧
      u.trace.receipt.what.recipient = b.creditor ∧
      u.trace.receipt.time.through d = true ∧
      u.vesting = some ⟨h.pact.key,.thing k,h.pact.receiver,d⟩ := by
  obtain ⟨u,e,l,v,o,_,t,q,rfl⟩ := g
  have member : u ∈ entries h k := by rw [l]; simp
  have pair := List.mem_filter.mp member
  obtain ⟨_,_,_,_,_,rec,_,_,_,_,_,_,vest⟩ := q
  obtain ⟨z,w,ag,subj,person,_⟩ := vest rfl
  change u.vesting = some z at w
  obtain rfl := Option.some.inj (w.symm.trans v)
  refine ⟨u,pair.1,o,(beq_iff_eq ..).mp pair.2,rec,t,?_⟩
  rw [w]
  change z.agreement = h.pact.key at ag
  change z.subject = .thing k at subj
  change z.owner = h.pact.receiver at person
  rw [← ag,← subj,← person]

def byTime (t : Moment) (x : Option Moment) := x.any (fun d => d.through t)

theorem byTime_iff (t x) :
    byTime t x = true ↔ ∃ d, x = some d ∧ d.through t = true := by
  cases x <;> simp [byTime,Option.any]

def later (x y : Option Moment) : Option Moment := do
  let a ← x
  let b ← y
  return if a.through b then b else a

theorem later_iff (x y t) :
    byTime t (later x y) = true ↔ byTime t x = true ∧ byTime t y = true := by
  cases x <;> cases y <;> simp [later,byTime,Option.any]
  split <;> simp only [Moment.through_iff] at * <;> omega

def lastHand (b : Bond) (h : History) : List Key → Option Moment
  | [] => some h.pact.date
  | k::ks => later (stamp b h k) (lastHand b h ks)

def Received (b : Bond) (h : History) (k : Key) (t : Moment) :=
  ∃ d, Conveyed b h k d ∧ d.through t = true

theorem received_iff (b h k t) :
    byTime t (stamp b h k) = true ↔ Received b h k t := by
  simp only [byTime_iff,stamp_iff,Received]

theorem allGoods (b h ks t) : byTime t (lastHand b h ks) = true ↔
    h.pact.date.through t = true ∧ ∀ k ∈ ks, Received b h k t := by
  induction ks with
  | nil => simp [lastHand,byTime,Option.any]
  | cons k ks ih =>
    simp only [lastHand,later_iff,ih,received_iff,List.forall_mem_cons]
    exact and_left_comm

def acquiredGoods (b : Bond) (h : History) (t : Moment) :=
  h.pact.goods.filter (fun k => byTime t (stamp b h k))

theorem acquired_iff (b h t k) :
    k ∈ acquiredGoods b h t ↔ k ∈ h.pact.goods ∧ Received b h k t := by
  simp [acquiredGoods,List.mem_filter,received_iff]



def dateOfRight (d : Book) (h : History) (v : Standing) : Option Moment :=
  match h.pact.portion with
  | none => some h.pact.date
  | some (_,n) => do
    let a ← h.deed
    let s ← (adjudicate d.asset v a.x).share
    if s.acquired.b.units == n then some a.x.move.date else none

def RightReceived (d : Book) (h : History) (v : Standing) (t : Moment) :=
  match h.pact.portion with
  | none => h.pact.date.through t = true
  | some (_,n) => ∃ a s, h.deed = some a ∧ a.x.move.date.through t = true ∧
      Passed d.asset v a.x s ∧ s.acquired.b.units = n

theorem right_iff (d h v t) : byTime t (dateOfRight d h v) = true ↔ RightReceived d h v t := by
  unfold dateOfRight RightReceived
  cases h.pact.portion with
  | none => rfl
  | some q =>
    cases h.deed with
    | none => simp [byTime,Option.any]
    | some a =>
      simp only [← adjudicate_iff]
      cases e : (adjudicate d.asset v a.x).share with
      | none => simp [e,byTime,Option.any]
      | some s =>
        by_cases n : s.acquired.b.units = q.2 <;> simp [e,byTime,Option.any,n]

def completion (b : Bond) (d : Book) (h : History) (v : Standing) :=
  if v.accord then later (dateOfRight d h v) (lastHand b h h.pact.goods) else none

def Provided (b : Bond) (d : Book) (h : History) (v : Standing) (t : Moment) :=
  v.accord = true ∧ RightReceived d h v t ∧ h.pact.date.through t = true ∧
  ∀ k ∈ h.pact.goods, Received b h k t

theorem completion_iff (b d h v t) :
    byTime t (completion b d h v) = true ↔ Provided b d h v t := by
  cases e : v.accord <;> simp [completion,e,Provided,later_iff,allGoods,right_iff,
    show byTime t none = false from rfl]

theorem first {b d h v u} (x : completion b d h v = some u) (t : Moment) :
    Provided b d h v t ↔ u.through t = true := by
  rw [← completion_iff,x]
  rfl

end Dogma.Substitute.Receipt.RestByRight
