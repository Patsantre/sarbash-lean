import Dogma.NegotiationInterestArgument



set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse.Duration
open SignatureUse (Together Realized)
open Interest (Admissible Entered)

structure Shift where
  obligation : Bond
  notice : Key
  version : Key
  act : Key
  first : Moment
  invoked : Moment
  deriving DecidableEq

def pair (x : Input) (y : Shift) :=
  let c := x.file.c
  let b := y.obligation
  (b.debtor==c.left && b.creditor==c.right) || (b.debtor==c.right && b.creditor==c.left)
def valid (x : Input) (y : Shift) :=
  x.price.original==x.price.claimed && y.obligation.deal==x.file.c.deal &&
  pair x y && decide (0<y.obligation.units) && y.obligation.conduct==.doAct &&
  y.notice==x.file.clause.notice && y.version==x.file.clause.version &&
  x.file.reading.any (fun r => r.act.uid==y.act && r.act.time.earlier y.first &&
    r.act.time.earlier y.invoked)

theorem fixed (x y) : valid x y=true ↔
    x.price.original=x.price.claimed ∧ y.obligation.deal=x.file.c.deal ∧
    ((y.obligation.debtor=x.file.c.left ∧ y.obligation.creditor=x.file.c.right) ∨
      (y.obligation.debtor=x.file.c.right ∧ y.obligation.creditor=x.file.c.left)) ∧
    0<y.obligation.units ∧ y.obligation.conduct=.doAct ∧ y.notice=x.file.clause.notice ∧
    y.version=x.file.clause.version ∧ ∃ r, x.file.reading=some r ∧ r.act.uid=y.act ∧
      r.act.time.earlier y.first=true ∧ r.act.time.earlier y.invoked=true := by
  cases q : x.file.reading <;> simp [valid,pair,q,Option.any,and_assoc]

def gain (x : Input) (y : Shift) :=
  (y.obligation.debtor==x.file.c.left && y.first.earlier y.invoked) ||
  (y.obligation.creditor==x.file.c.left && y.invoked.earlier y.first)

def Advantage (x : Input) (y : Shift) :=
  (y.obligation.debtor=x.file.c.left ∧ y.first.earlier y.invoked=true) ∨
  (y.obligation.creditor=x.file.c.left ∧ y.invoked.earlier y.first=true)
theorem gain_iff (x y) : gain x y=true ↔ Advantage x y := by simp [gain,Advantage]

private def selectRows (x : Input) (u : Bool) (s k : Bool) : List Answer :=
  ((SignatureUse.evaluate (edition x.file k) s).getD []).bind fun r =>
    (r.outcomes.filter fun v => v.gain == (r.linkedUse && u)).map fun v =>
      ⟨k,r.hidden,r.draft,r.linkedUse,v⟩



def evaluate (x : Input) (u : Bool) (s : Bool) : Option (List Answer) :=
  if Interest.usable x.file then some (x.recognition.options.bind (selectRows x u s))
  else none

def Possible (x : Input) (u : Bool) (s : Bool) (a : Answer) : Prop :=
  ∃ rows, evaluate x u s = some rows ∧ a ∈ rows

private theorem selected (x : Input) (u : Bool) (s k : Bool) (a : Answer) :
    a ∈ selectRows x u s k ↔ a.recognized = k ∧
      Together (edition x.file k) s a.hidden a.draft a.linked a.result ∧
      a.result.gain = (a.linked && u) := by
  unfold selectRows
  rw [Joint.collect]
  constructor
  · rintro ⟨⟨h,d,r,os⟩,hr,mem⟩
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp mem
    obtain ⟨mv,ev⟩ := List.mem_filter.mp p
    cases eq : SignatureUse.evaluate (edition x.file k) s with
    | none => simp [eq] at hr
    | some rs => exact ⟨rfl, ⟨rs, os, eq, by simpa [eq] using hr, mv⟩, (beq_iff_eq ..).mp ev⟩
  · rintro ⟨rfl, ⟨rs,os,eq,mr,mv⟩, ev⟩
    exact ⟨⟨a.hidden,a.draft,a.linked,os⟩, by simpa [eq] using mr,
      List.mem_map.mpr ⟨a.result,List.mem_filter.mpr ⟨mv,(beq_iff_eq ..).mpr ev⟩,rfl⟩⟩


theorem realized_iff (x : Input) (u : Bool) (s : Bool) (a : Answer) :
    Possible x u s a ↔ x.recognition.allows a.recognized = true ∧
      Together (edition x.file a.recognized) s a.hidden a.draft a.linked a.result ∧
      a.result.gain = (a.linked && u) := by
  constructor
  · rintro ⟨rows,hr,m⟩
    unfold evaluate at hr
    split at hr
    · cases hr
      obtain ⟨k,hk,w⟩ := Joint.collect.mp m
      obtain ⟨rfl,t⟩ := (selected ..).mp w
      exact ⟨(Evidence.option_iff ..).mp hk,t⟩
    · contradiction
  · rintro ⟨hk,t,e⟩
    have ok : Admissible x.file := ((SignatureUse.together_iff ..).mp t).1
    exact ⟨_, if_pos ((Interest.usable_iff ..).mpr ok),
      Joint.collect.mpr ⟨a.recognized,(Evidence.option_iff ..).mpr hk,
        (selected ..).mpr ⟨rfl,t,e⟩⟩⟩


theorem earlierInput (x s a) : Possible x (own x) s a ↔ PriceUse.Possible x s a := by
  rw [realized_iff,old_iff]

def report (x : Input) (y : Shift) (s : Bool) : Option (List Record) :=
  if valid x y then
    (evaluate x (gain x y) s).map fun rs => rs.map fun a =>
      ⟨a,x.permitted,planned x,receipt x,0,comment page17 x a⟩
  else none

def Listed (x : Input) (y : Shift) (s : Bool) (r : Record) :=
  ∃ rows, report x y s=some rows ∧ r ∈ rows

theorem listed_iff (x y s r) : Listed x y s r ↔
    valid x y=true ∧ Possible x (gain x y) s r.choice ∧
    r.permission=x.permitted ∧ (r.expected=true ↔ Aim.profitByReading ∈ x.aims) ∧
    r.received=receipt x ∧ r.allocatedToWriter=0 ∧ r.author=comment page17 x r.choice := by
  cases r with
  | mk a p e d n c =>
    cases h : valid x y
    · simp [Listed,report,h]
    cases q : evaluate x (gain x y) s with
    | none => simp [Listed,report,h,Possible,q]
    | some rs =>
      have plan : e=planned x ↔ (e=true ↔ Aim.profitByReading ∈ x.aims) := by
        rw [Bool.eq_iff_iff]
        simp [planned]
      simp [Listed,report,h,Possible,q,List.mem_map,eq_comm (b:=p),eq_comm (b:=e),
        eq_comm (b:=d),eq_comm (b:=n),eq_comm (b:=c),plan,and_assoc]
      constructor
      · rintro ⟨a',h',rfl,u⟩
        exact ⟨h',u⟩
      · exact fun z => ⟨a,z.1,rfl,z.2⟩

theorem author (x y s r) (h : Listed x y s r) :
    (r.author.formalArgument=true ↔ r.choice.recognized=true ∧ Entered x.file ∧
      x.file.clause.ambiguous=true) ∧
    (r.author.intendedLure=true ↔ x.file.clause.ambiguous=true ∧ r.choice.hidden=true ∧
      Aim.profitByReading ∈ x.aims) ∧
    (r.author.possibleReproach=true ↔ r.choice.recognized=true ∧ Realized x.file ∧
      Advantage x y ∧ x.file.clause.ambiguous=true ∧ (s=true → r.choice.hidden=true)) := by
  obtain ⟨_,p,_,_,_,_,e⟩ := (listed_iff ..).mp h
  obtain ⟨_,t,w⟩ := (realized_iff ..).mp p
  obtain ⟨_,_,_,a,b,c,d⟩ := (SignatureUse.facts_iff ..).mp t
  have all : intact page17=true := by simp [intact]
  rw [e]
  simp only [comment,all,Bool.and_eq_true,true_and,b.trap,c.signature,d,w,a,
    entered_iff,linked_iff,planned,decide_eq_true_eq,gain_iff]
  simp [edition,and_assoc]
  intro f g
  simp [f,g]

end Dogma.Faith.Negotiations.PriceUse.Duration
