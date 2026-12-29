import Dogma.CreditorInterestTrials
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace Dogma.Redress.RemainingCredit
open Delay DefaultTime Cooperate




def assigned (start : Key → Nat) (e : Item Delivery) : Part :=
  ⟨start e.uid,start e.uid+e.what.units⟩

def paid (c : Case) := c.paid.filter (fun e => e.time.through c.cut && c.claim.direct e)

def disjoint (a b : Part) := decide (a.hi≤b.lo ∨ b.hi≤a.lo)
def ledger (c : Case) (start : Key → Nat) (due : Moment) : Calendar :=
  ⟨c.claim,due,(paid c).map (fun e => (assigned start e,e.time)),[]⟩

def consistent (c : Case) (start : Key → Nat) :=
  (paid c).all fun e => (assigned start e).fits c.claim.units &&
    (paid c).all fun a => a.uid==e.uid || disjoint (assigned start a) (assigned start e)

theorem allocation (c : Case) (start : Key → Nat) :
    consistent c start=true ↔
      ∀ e ∈ paid c, start e.uid<start e.uid+e.what.units ∧
      start e.uid+e.what.units≤c.claim.units ∧
      ∀ a ∈ paid c, a.uid=e.uid ∨ start a.uid+a.what.units≤start e.uid ∨
        start e.uid+e.what.units≤start a.uid := by
  simp [consistent,List.all_eq_true,assigned,Part.fits,disjoint,and_assoc]

def protectedPart (c : Case) (start : Key → Nat) (due : Moment) (p : Part) :=
  p.fits c.claim.units && p.members.all (fun i => openAt (ledger c start due) i c.cut)

theorem usable (c : Case) (start : Key → Nat) (due : Moment) (p : Part) :
    protectedPart c start due p=true ↔
      p.lo<p.hi ∧ p.hi≤c.claim.units ∧
      ∀ i, p.lo≤i ∧ i<p.hi → openAt (ledger c start due) i c.cut=true := by
  simp [protectedPart,List.all_eq_true,part,Part.fits,and_assoc]

def entry (c : Case) (p : Part) (stop : Moment) : Span :=
  ⟨c.claim,p,c.cut,stop,c.noOtherWay,false⟩

def certified (v : Bool) (c : Case) (start : Key → Nat) (due : Moment)
    (g : Block) (p : Part) (stop : Moment) :=
  if current v c g && decide (g ∈ c.blocked) && consistent c start &&
      protectedPart c start due p && c.cut.earlier stop && g.cured.all (stop.through ·) then
    some ({ledger c start due with barriers:=[entry c p stop]})
  else none

theorem attached_iff (v : Bool) (c : Case) (start : Key → Nat) (due : Moment)
    (g : Block) (p : Part) (stop : Moment) (z : Calendar) :
    certified v c start due g p stop=some z ↔
      current v c g=true ∧ g ∈ c.blocked ∧ consistent c start=true ∧
      protectedPart c start due p=true ∧ c.cut.earlier stop=true ∧
      g.cured.all (stop.through ·)=true ∧
      {ledger c start due with barriers:=[entry c p stop]}=z := by
  unfold certified
  rw [Defects.if_result]
  simp [and_assoc]

theorem during {v : Bool} {c : Case} {start : Key → Nat} {due : Moment}
    {g : Block} {p : Part} {stop : Moment} {z : Calendar}
    (ok : certified v c start due g p stop=some z) (h : c.noOtherWay=true)
    (n : Nat) (belongs : p.lo≤n ∧ n<p.hi) (t : Moment)
    (now : c.cut.through t=true) (still : t.earlier stop=true) :
    lateDebt z n t=false ∧ ForcedUse.use .status z n t=false ∧
    ForcedUse.sanction z n t true=false := by
  obtain ⟨_,_,_,good,endAt,_,rfl⟩ := (attached_iff _ _ _ _ _ _ _ _).mp ok
  have pOk := (Bool.and_eq_true ..).mp good |>.1
  let l := {ledger c start due with barriers:=[entry c p stop]}
  have barrier : prevents l n t=true := by
    have covers : p.covers n=true := by simp [Part.covers,belongs,belongs.1,belongs.2]
    simp [prevents,l,entry,affects,ledger,ongoing,pOk,covers,now,still,endAt,h]
  have a := ForcedUse.stopped l n t barrier .status true
  exact ⟨(excludes _ _ _ barrier).1,a.2,a.1⟩

def rolling (v : Bool) (c : Case) (start : Key → Nat) (due : Moment)
    (g : Block) (p : Part) (stop t : Moment) : Option Calendar :=
  if c.cut.through t && consistent {c with cut:=t} start then
    (certified v c start due g p stop).map fun z =>
      {z with stops:=(ledger {c with cut:=t} start due).stops}
  else none

theorem rolling_iff (v c start due g p stop t z) :
    rolling v c start due g p stop t=some z ↔ c.cut.through t=true ∧
      consistent {c with cut:=t} start=true ∧
      ∃ a, certified v c start due g p stop=some a ∧
      {a with stops:=(ledger {c with cut:=t} start due).stops}=z := by
  unfold rolling
  rw [Defects.if_result]
  simp [and_assoc]

theorem current_iff (c : Case) (start due n t) (h : t.through c.cut=true) :
    openAt (ledger c start due) n t=true ↔ n<c.claim.units ∧
      ∀ e ∈ c.paid, c.claim.direct e=true → e.time.through t=true →
        (assigned start e).covers n=false := by
  simp only [openAt,ledger,paid,List.all_eq_true,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro e he good now
    have cut : e.time.through c.cut=true := by
      simp only [Moment.through_iff] at *
      omega
    rcases b _ ⟨e,⟨he,cut,good⟩,rfl⟩ with x|y
    · simpa using x
    · change t.earlier e.time=true at y
      simp only [Moment.through_iff,Moment.before_iff] at *
      omega
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro _ ⟨e,⟨he,_,good⟩,rfl⟩
    by_cases now : e.time.through t=true
    · left
      simpa using b e he good now
    · right
      change t.earlier e.time=true
      simp only [Moment.through_iff,Moment.before_iff] at *
      omega

theorem open_iff {v c start due g p stop t z} (h : rolling v c start due g p stop t=some z)
    (n : Nat) (s : Moment) (h₁ : s.through t=true) :
    openAt z n s=true ↔ n<c.claim.units ∧
      ∀ e ∈ c.paid, c.claim.direct e=true → e.time.through s=true →
        (assigned start e).covers n=false := by
  obtain ⟨_,_,a,ha,rfl⟩ := (rolling_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (attached_iff ..).mp ha
  exact current_iff {c with cut:=t} start due n s h₁

namespace Trials
open Fault.Trials (day)

def forty : Item Delivery := {offered.act with uid:=8,time:=⟨4,0⟩, what:={offered.act.what with units:=40}}
def c := {noOrder with paid:=[forty]}
def tender (n : Nat) (prev : Item Delivery := forty) : Case :=
  let a := {offered with act:={offered.act with what:={offered.act.what with units:=n}}}
  {c with blocked:=[{missing with response:=.refusal a true}],paid:=[prev]}

theorem remainder :
    creditorLate (tender 60)=true ∧ creditorLate (tender 100)=false ∧
    ordinary true (tender 60)=true ∧ ordinary true (tender 100)=false ∧
    ordinary true (tender 59)=false ∧ ordinary true (tender 61)=false ∧
    ordinary true (tender 60 {forty with uid:=10})=false ∧
    ordinary true (tender 60 {forty with time:=⟨5,2⟩})=false ∧
    ordinary true (tender 100 {forty with time:=⟨5,4⟩})=true ∧
    ordinary true (tender 60 {forty with time:=⟨5,4⟩})=false ∧
    ordinary true (tender 60 {forty with what:={forty.what with forKey:=5}})=false := by
  decide

def calendar (atUnit : Nat) (p : Part) :=
  certified true c (fun _ => atUnit) (day 5) missing p (day 11)

theorem original :
    (interval true c missing ⟨40,100⟩ (day 11)).isSome=true ∧
    (interval true c missing ⟨0,60⟩ (day 11)).isSome=false ∧
    (calendar 0 ⟨40,100⟩).map (fun z => ForcedUse.amount .status z (day 10))=some 0 ∧
    (calendar 0 ⟨0,60⟩).isSome=false ∧ (calendar 60 ⟨40,100⟩).isSome=false ∧
    (calendar 60 ⟨0,60⟩).map (fun z => ForcedUse.amount .status z (day 10))=some 0 ∧
    (calendar 61 ⟨0,60⟩).isSome=false ∧
    ForcedUse.Trials.daily ForcedUse.Trials.closed=some 2 ∧
    ForcedUse.charge .status ForcedUse.Trials.closed (fun _ => day 3)
      ForcedUse.Trials.term .citation (fun _ => some 1) 1 3=none := by
  repeat' first | apply And.intro | rfl

def twenty : Item Delivery := {forty with uid:=12,time:=day 11,what:={forty.what with units:=20}}
def later (atUnit : Nat) (asOf : Moment) :=
  rolling true {c with paid:=[forty,twenty]} (fun k => if k=8 then 0 else atUnit)
    (day 5) missing ⟨40,100⟩ (day 11) asOf

theorem afterPayment :
    (later 40 (day 10)).map (fun z => ForcedUse.amount .status z (day 10))=some 0 ∧
    (later 40 (day 11)).map (fun z => ForcedUse.amount .status z (day 10))=some 0 ∧
    (later 40 (day 11)).map (fun z => ForcedUse.amount .status z (day 11))=some 40 ∧
    (later 40 (day 11)).map (fun z => openAt z 40 (day 10))=some true ∧
    (later 40 (day 11)).map (fun z => openAt z 40 (day 11))=some false ∧
    (later 39 (day 11))=none ∧ (later 40 (day 8))=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Redress.RemainingCredit
