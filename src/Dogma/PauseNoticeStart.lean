import Dogma.PauseNoticeClock



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Notice
open Desk (Case doc main policy combined extra received)

def journal (x : Case) (t : Moment) := x.file.paid.filter (fun e => e.time.through t)
def total (x : Case) (t : Moment) :=
  Ledger.total (Ledger.applyTo (doc x) (main x).demand t) (journal x t)
def collected (x : Case) := {x.file with request := combined x}



def ordered (x : Case) (t : Moment) :=
  (journal x t).all (fun e => e.uid != (main x).demand &&
    (!Ledger.allowed (doc x) t e || (extra x).all fun p => (received x p).earlier e.time))

def balance (x : Case) (t : Moment) :=
  if ordered x t then (Maturity.close (collected x) t).map (·.onDemand) else none

def Books (x : Case) (t : Moment) :=
  Register.Supported (doc x) (policy x) x.file.face t (journal x t) [combined x] ∧
  Trace.Admissible (journal x t) ∧
  ∀ e ∈ journal x t, e.uid ≠ (main x).demand ∧
    (Ledger.allowed (doc x) t e = true → ∀ p ∈ extra x, (received x p).earlier e.time = true)

theorem ordered_iff (x t) : ordered x t = true ↔
    ∀ e ∈ journal x t, e.uid ≠ (main x).demand ∧
      (Ledger.allowed (doc x) t e = true → ∀ p ∈ extra x, (received x p).earlier e.time = true) := by
  have k (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by cases a <;> simp
  simp only [ordered,List.all_eq_true,Bool.and_eq_true,bne_iff_ne,k]

theorem sameMoney {x t} (h : Books x t) :
    Ledger.total (Ledger.allowed (doc x) t) (journal x t) = total x t := by
  have same : ∀ e ∈ journal x t, Ledger.allowed (doc x) t e =
      Ledger.applyTo (doc x) (main x).demand t e := by
    intro e m
    cases a : Ledger.allowed (doc x) t e with
    | false => simp [Ledger.applyTo,a]
    | true =>
      obtain ⟨f,i,op⟩ := h.1.2.2.2.2 e m a
      have eq : f = combined x := by simpa using i
      subst f
      have call : (main x).demand = e.what.call := ((Register.open_iff ..).mp op).1
      simp [Ledger.applyTo,a,call]
  unfold total
  generalize journal x t = es at same ⊢
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [Ledger.total,Ledger.total,same e (.head _),ih (fun z m => same z (.tail _ m))]

theorem bounds {x t} (h : Books x t) :
    total x t ≤ x.file.request.requested ∧ x.file.request.requested ≤ x.file.face := by
  have p := h.1.2.2.1 (combined x) (.head _)
  exact ⟨p.2.2.2.2.2.1,p.2.2.2.1⟩



theorem balance_iff (x t n) : balance x t = some n ↔
    Books x t ∧ n + total x t = x.file.request.requested := by
  have eq : Maturity.close (collected x) t =
      Register.discharge (doc x) (policy x) x.file.face (combined x) [] t (journal x t) := rfl
  constructor
  · intro h
    unfold balance at h
    split at h
    · rename_i a
      rw [eq] at h
      obtain ⟨z,q,rfl⟩ := Option.map_eq_some'.mp h
      obtain ⟨u,v,_,l,k⟩ := (Register.discharge_iff ..).mp q
      have b : Books x t := ⟨u,v,(ordered_iff ..).mp a⟩
      rw [sameMoney b] at l
      change z.onDemand = min z.remainingLimit (x.file.request.requested - total x t) at k
      obtain ⟨lo,hi⟩ := bounds b
      exact ⟨b,by omega⟩
    · contradiction
  · rintro ⟨b,r⟩
    rw [balance,if_pos ((ordered_iff ..).mpr b.2.2),eq]
    apply Option.map_eq_some'.mpr
    refine ⟨⟨x.file.face,x.file.face - total x t,n⟩, (Register.discharge_iff ..).mpr
      ⟨b.1,b.2.1,rfl,by rw [sameMoney b],?_⟩,rfl⟩
    change n = min (x.file.face - total x t) (x.file.request.requested - total x t)
    have hi := (bounds b).2
    omega

structure Input where
  desk : Case
  source : Source
  act : Inaction.PauseRecord
  invoked : List Docket.Indication
  moneyComplete : Evidence

def log (x : Input) : Standstill.Input := ⟨x.desk.file,x.act,x.invoked,x.desk.cut⟩
def inquiry (x : Input) := (log x).caseFile
def selected (x : Input) := {inquiry x with signs := x.invoked}



def included (x : Input) (s : Docket.Indication) : Bool :=
  match s.topic with
  | .supplement i _ _ => ((inquiry x).f.additions.get? i).any
      (fun p => decide (p ∈ extra x.desk))
  | _ => true

def grounds (x : Input) :=
  Docket.Advice.declared (log x).decision && x.invoked.all (included x) &&
    Docket.justified (selected x) == Support.yes

def Chosen (x : Input) :=
  (∀ s ∈ x.invoked, s ∈ x.desk.file.signs ∧ s.known.through x.desk.file.start = true ∧
    s.doc = (doc x.desk).id ∧ s.request = (main x.desk).demand) ∧
  (∀ s ∈ x.invoked, included x s = true) ∧
  ∃ s ∈ x.invoked, Docket.Reasonable (inquiry x) s

theorem grounds_iff (x) : grounds x = true ↔ Chosen x := by
  simp only [grounds,Docket.Advice.declared,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_assoc,Docket.justified_iff]
  rfl


theorem supported {x} (h : Chosen x) : Docket.justified (inquiry x) = .yes := by
  obtain ⟨s,m,p⟩ := h.2.2
  exact (Docket.justified_iff _).mpr ⟨s,(h.1 s m).1,p⟩

def permission (x : Input) : Option Nat :=
  let d := x.desk
  if admissible d x.source && d.file.start.through d.cut && x.moneyComplete == Evidence.yes &&
     Docket.pending (inquiry x) && grounds x then
    (balance d d.file.start).bind fun n => if 0 < n then some n else none
  else none

def Permitted (x : Input) (n : Nat) :=
  let d := x.desk
  Within d x.source ∧ d.file.start.through d.cut = true ∧ x.moneyComplete = .yes ∧
  Docket.AtIssue (inquiry x) ∧ Chosen x ∧ Books d d.file.start ∧
  n + total d d.file.start = d.file.request.requested ∧ 0 < n

theorem permission_iff (x n) : permission x = some n ↔ Permitted x n := by
  have k (v : Option Nat) :
      (v.bind fun m => if 0 < m then some m else none) = some n ↔ v = some n ∧ 0 < n := by
    cases v with
    | none => simp
    | some m => by_cases h : 0 < m <;> simp [h] <;> intro e <;> subst n <;> omega
  have branch (a : Bool) (v : Option Nat) : (if a then v else none) = some n ↔ a = true ∧ v = some n := by cases a <;> simp
  simp only [permission,branch,Bool.and_eq_true,beq_iff_eq,
    admissible_iff,Docket.pending_iff,grounds_iff,k,balance_iff,Permitted,and_assoc]

def recorded (x : Input) :=
  Standstill.happened (log x) && x.act.inventory == Evidence.yes &&
  (journal x.desk x.desk.cut).all (fun e => e.uid != x.act.id)

def Recorded (x : Input) :=
  Standstill.happened (log x) = true ∧ x.act.inventory = .yes ∧
  ∀ e ∈ journal x.desk x.desk.cut, e.uid ≠ x.act.id

theorem recorded_iff (x) : recorded x = true ↔ Recorded x := by
  simp [recorded,Recorded,List.all_eq_true,and_assoc]

theorem orders {x} (h : Recorded x) :
    let a := log x
    Standstill.orders a = [Standstill.order a a.people.named,Standstill.order a a.people.principal] ∧
    (Standstill.order a a.people.named).recipient ≠ (Standstill.order a a.people.principal).recipient :=
  (Standstill.pair_iff _).mpr h.1

end Dogma.Guarantee.Pause.Notice
