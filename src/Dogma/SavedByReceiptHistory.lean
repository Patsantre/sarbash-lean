import Dogma.SavedByReceipt
import Dogma.CashObligation




set_option autoImplicit false

namespace Dogma.Foreign.SavedByReceipt
open Actor LeasePeril

structure Address where
  debt : Bond
  offer : Item Delivery
  asset : Key
  deriving Repr, DecidableEq

structure Move where
  address : Address
  reply : Option (Item PersonalOffer.Response)
  causal : Bool
  deriving Repr, DecidableEq

def addressed (a : Address) (x : Input) :=
  matchesBasis x && a.debt == x.r.principal && a.offer == x.r.proposal && a.asset == x.pledged

def Matches (a : Address) (x : Input) : Prop :=
  Fixed x ∧ a.debt = x.r.principal ∧ a.offer = x.r.proposal ∧ a.asset = x.pledged

theorem addressed_iff (a x) : addressed a x = true ↔ Matches a x := by
  simp [addressed, matches_iff, Matches, and_assoc]



def route (xs : List Input) (a : Address) : Option Input :=
  match xs.filter (addressed a) with
  | [x] => some x
  | _ => none

def Unique (xs : List Input) (a : Address) (x : Input) : Prop :=
  Matches a x ∧ ∃ left right, xs = left ++ x :: right ∧
    (∀ y ∈ left, ¬ Matches a y) ∧ (∀ y ∈ right, ¬ Matches a y)

theorem empty_iff (a : Address) (xs : List Input) :
    xs.filter (addressed a) = [] ↔ ∀ y ∈ xs, ¬ Matches a y := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases h : addressed a y <;> simp [List.filter, ← addressed_iff, h, ih]

theorem route_iff (xs a x) : route xs a = some x ↔ Unique xs a x := by
  have one : route xs a = some x ↔ xs.filter (addressed a) = [x] := by
    unfold route
    match xs.filter (addressed a) with
    | [] | [_] | _::_::_ => simp
  rw [one]
  clear one
  induction xs with
  | nil =>
    simp only [List.filter, Unique]
    constructor
    · intro h; cases h
    · rintro ⟨_,l,r,h,_⟩
      cases l <;> cases h
  | cons y ys ih =>
    constructor
    · rw [List.filter]
      split
      · next h =>
        intro q
        obtain ⟨rfl,n⟩ := List.cons.inj q
        exact ⟨(addressed_iff ..).mp h,[],ys,rfl,by simp,(empty_iff ..).mp n⟩
      · next h =>
        intro q
        obtain ⟨m,l,r,e,b,c⟩ := ih.mp q
        refine ⟨m,y::l,r,by rw [e]; rfl,?_,c⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|u
        · exact fun f => Bool.false_ne_true (h.symm.trans ((addressed_iff ..).mpr f))
        · exact b z u
    · rintro ⟨m,l,r,e,b,c⟩
      rw [e]
      clear e ih
      induction l with
      | nil =>
        simp [List.filter, (addressed_iff ..).mpr m, (empty_iff ..).mpr c]
      | cons z zs step =>
        have n : addressed a z = false := Bool.eq_false_iff.mpr
          (fun h => b z (by simp) ((addressed_iff ..).mp h))
        simp [List.filter, n, step (fun w p => b w (List.mem_cons_of_mem _ p))]

abbrev Note := Item PersonalOffer.Response

def history (m : Move) : List Note :=
  match m.reply with
  | none => []
  | some r => [r]



def observe (x : Input) (m : Move) (now : Moment) :=
  (PersonalOffer.given x.tender now (history m)).head?

def Directed (x : Input) (m : Move) (now : Moment) (r : Note) : Prop :=
  m.reply = some r ∧ By r.time now ∧ r.uid ≠ x.r.proposal.uid ∧
  r.deal = x.r.principal.deal ∧ r.what.byWhom = x.r.principal.creditor ∧
  r.what.toWhom = x.r.proposal.what.giver ∧ r.what.debt = x.r.principal ∧
  r.what.offer = x.r.proposal.uid ∧ Before x.r.proposal.time r.time ∧
  ∀ a ∈ opened x.r, a.uid ≠ r.uid

theorem observe_iff (x m now r) :
    observe x m now = some r ↔ Directed x m now r := by
  have mem : observe x m now = some r ↔
      r ∈ PersonalOffer.given x.tender now (history m) := by
    unfold observe PersonalOffer.given history
    cases m.reply with
    | none => simp
    | some y =>
      cases s : y.time.through now <;> cases t : PersonalOffer.related x.tender y <;>
        simp [List.filter,s,t,eq_comm]
  have entry : r ∈ history m ↔ m.reply = some r := by
    cases e : m.reply <;> simp [history,e,eq_comm]
  rw [mem,PersonalOffer.directed,entry,Moment.through_iff,Moment.before_iff]
  rfl

def choice (o : Option Note) := o.map (fun r => r.what.act)
def accepted (o : Option Note) := choice o == some .accept

def timely (x : Input) (v : View) (m : Move) (o : Option Note) :=
  m.causal && o.any (fun r => r.time.earlier (endpoint v.stop x.l))

def Accepted (o : Option Note) : Prop := ∃ r, o = some r ∧ r.what.act = .accept

def TimelyCause (x : Input) (v : View) (m : Move) (o : Option Note) : Prop :=
  m.causal = true ∧ ∃ r, o = some r ∧ Before r.time (endpoint v.stop x.l)

theorem accepted_iff (o) : accepted o = true ↔ Accepted o := by
  cases o <;> simp [accepted,choice,Accepted]

theorem timely_iff (x v m o) : timely x v m o = true ↔ TimelyCause x v m o := by
  cases o <;> simp [timely,TimelyCause,Option.any,Before,Moment.before_iff]



structure Result where
  file : Input
  seen : Option Note
  report : Report
  deriving Repr, DecidableEq

def ready (x : Input) (m : Move) (now : Moment) :=
  x.r.intact && x.r.principal.basis == .agreement && cashBond x.r.principal &&
  PersonalOffer.available x.tender now (history m)

def Admissible (x : Input) (m : Move) (now : Moment) : Prop :=
  x.r.intact = true ∧ x.r.principal.basis = .agreement ∧
  x.r.principal.conduct = .doAct ∧ (∃ cur, x.r.principal.object = .money cur) ∧
  PersonalOffer.available x.tender now (history m) = true

theorem ready_iff (x m now) : ready x m now = true ↔ Admissible x m now := by
  simp [ready,Admissible,cashBond_iff,and_assoc]

def run (xs : List Input) (v : View) (m : Move) (now : Moment) : Option Result := do
  let x ← route xs m.address
  if ready x m now then
    let o := observe x m now
    some ⟨x,o,assess x v (accepted o) (timely x v m o)⟩
  else none

def History (xs : List Input) (v : View) (m : Move) (now : Moment) (z : Result) : Prop :=
  Unique xs m.address z.file ∧ Admissible z.file m now ∧
  (∀ r, z.seen = some r ↔ Directed z.file m now r) ∧
  ∃ b k, (b = true ↔ Accepted z.seen) ∧
    (k = true ↔ TimelyCause z.file v m z.seen) ∧ Meaning z.file v b k z.report

theorem run_iff (xs v m now z) : run xs v m now = some z ↔ History xs v m now z := by
  constructor
  · intro h
    cases e : route xs m.address with
    | none => simp [run,e] at h
    | some x =>
      cases j : ready x m now with
      | false => simp [run,e,j] at h
      | true =>
        simp [run,e,j] at h
        subst z
        exact ⟨(route_iff ..).mp e,(ready_iff ..).mp j,observe_iff x m now,
          _,_,accepted_iff _,timely_iff ..,(assess_iff ..).mp rfl⟩
  · rintro ⟨u,a,obs,b,k,hb,hk,h⟩
    have eq : observe z.file m now = z.seen := by
      have same (r) := (observe_iff z.file m now r).trans (obs r).symm
      cases p : observe z.file m now with
      | none =>
        cases q : z.seen with
        | none => rfl
        | some r => exact (p.symm.trans ((same r).mpr q))
      | some r => exact ((same r).mp p).symm
    have y := Bool.eq_iff_iff.mpr ((accepted_iff ..).trans hb.symm)
    have w := Bool.eq_iff_iff.mpr ((timely_iff ..).trans hk.symm)
    simp only [run,(route_iff ..).mpr u,bind,Option.some_bind,(ready_iff ..).mpr a,
      if_true,eq,y,w,(assess_iff ..).mpr h]


theorem rejected_iff (xs v m now) :
    run xs v m now = none ↔ ¬ ∃ x, Unique xs m.address x ∧ Admissible x m now := by
  simp only [← route_iff, ← ready_iff]
  cases e : route xs m.address with
  | none => simp [run,e]
  | some x => cases h : ready x m now <;> simp [run,e,h]

end Dogma.Foreign.SavedByReceipt
