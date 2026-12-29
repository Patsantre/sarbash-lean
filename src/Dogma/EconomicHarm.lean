import Dogma.LossRight
import Dogma.InjuryPosition


set_option autoImplicit false
namespace Dogma.Injury.Restitution

structure Episode where
  incident : Redress.Incident
  event : Key
  arose : Moment
  deriving DecidableEq, Repr

def episode (x : Impact) : Episode := ⟨x.file.breach,x.loss.id,x.loss.atTime⟩

inductive Reason where
  | restore (harm : Episode)
  | independent (source : Key) (justified : Evidence)
  | unidentified
  deriving DecidableEq, Repr

structure Route where
  title : Bond
  reason : Reason
  lawBars : Bool
  termsBar : Bool
  termsValid : Bool
  deriving DecidableEq, Repr

structure File where
  impact : Impact
  cut : Moment
  known : Moment
  routes : List Route
  entries : List (Item Delivery)
  deriving Repr

def rule (r : Route) (n : Nat) : Other :=
  ⟨true,r.lawBars,r.termsBar,r.termsValid,n⟩

def appropriate (v : Reading) (f : File) (main : Bond) (r : Route) :=
  let a := r.title
  a.deal==main.deal && a.debtor==main.debtor && a.creditor==main.creditor &&
  a.object==main.object && a.conduct==.doAct && decide (0<a.units) &&
    !incompatible v (rule r 0) &&
  match r.reason with
  | .restore e => e==episode f.impact
  | .independent key ok => key==a.source && ok==.yes &&
      decide (volume a f.cut f.entries ≤ a.units)
  | .unidentified => false

def channels (f : File) (b : Bond) :=
  {title:=b,reason:=Reason.restore (episode f.impact),lawBars:=false,termsBar:=false,
   termsValid:=false : Route} :: f.routes

def linked (f : File) (b : Bond) (e : Item Delivery) :=
  (channels f b).any (fun r => r.title.direct e && r.reason==.restore (episode f.impact))

def accepted (f : File) (b : Bond) (e : Item Delivery) :=
  e.time.through f.cut && linked f b e

def volumeOf (f : File) (b : Bond) :=
  ((f.entries.filter (accepted f b)).map fun e => e.what.units).foldr Nat.add 0

def guard (v : Reading) (f : File) (b : Bond) :=
  Many.distinct ((channels f b).map fun r => r.title.key) &&
  f.routes.all (appropriate v f b) && Trace.ordered f.entries &&
  f.entries.all (fun e => !(linked f b e) || f.impact.loss.atTime.through e.time)

def accounts (v : Reading) (f : File) : Option (Bond × Nat) := do
  let b ← recovery f.impact f.cut f.known
  if guard v f b then some (b,volumeOf f b) else none

def Receives (f : File) (b : Bond) (e : Item Delivery) :=
  e.time.through f.cut=true ∧ ∃ r ∈ channels f b,
    Qualifies r.title e ∧ r.reason=.restore (episode f.impact)

theorem accepted_iff (f b e) : accepted f b e=true ↔ Receives f b e := by
  simp only [accepted,Receives,linked,Bool.and_eq_true,List.any_eq_true,direct_iff,beq_iff_eq]

theorem lawful (v f b r) : appropriate v f b r=true ↔
    r.title.deal=b.deal ∧ r.title.debtor=b.debtor ∧ r.title.creditor=b.creditor ∧
    r.title.object=b.object ∧ r.title.conduct=.doAct ∧ 0<r.title.units ∧
    r.lawBars=false ∧ (r.termsBar=true → v=.quotation ∧ r.termsValid=false) ∧
    (r.reason=.restore (episode f.impact) ∨
      r.reason=.independent r.title.source .yes ∧ volume r.title f.cut f.entries≤r.title.units) := by
  have ok : (!incompatible v (rule r 0))=true ↔
      r.lawBars=false ∧ (r.termsBar=true → v=.quotation ∧ r.termsValid=false) := by
    cases v <;> cases a : r.lawBars <;> cases c : r.termsBar <;> cases h : r.termsValid <;>
      simp [incompatible,rule,a,c,h]
  cases h : r.reason <;> simp only [appropriate,h,Bool.and_eq_true,ok,beq_iff_eq,decide_eq_true_eq] <;>
    simp [and_assoc]

def Accounted (v : Reading) (f : File) (b : Bond) :=
  recovery f.impact f.cut f.known=some b ∧
  Many.Distinct ((channels f b).map fun r => r.title.key) ∧
  (∀ r ∈ f.routes, appropriate v f b r=true) ∧ Trace.Admissible f.entries ∧
  ∀ e ∈ f.entries, linked f b e=false ∨ f.impact.loss.atTime.through e.time=true

theorem accounts_iff (v f b n) :
    accounts v f=some (b,n) ↔ Accounted v f b ∧ volumeOf f b=n := by
  simp only [accounts,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Prod.mk.injEq,guard,Accounted,Bool.and_eq_true,Many.distinct_iff,
    List.all_eq_true,Trace.ordered_iff,Bool.or_eq_true,Bool.not_eq_true',and_assoc]
  constructor
  · rintro ⟨_,r,i,j,k,l,rfl,e⟩
    exact ⟨r,i,j,k,l,e⟩
  rintro ⟨r,i,j,k,l,e⟩
  exact ⟨_,r,i,j,k,l,rfl,e⟩

theorem once {v f b} (g : Accounted v f b) :
    Trace.Admissible (f.entries.filter (accepted f b)) ∧
    ∀ a ∈ f.entries, ∀ c ∈ f.entries, a.uid=c.uid → a=c :=
  ⟨Trace.ordered_subset g.2.2.2.1 _,fun _ i _ j k => Trace.unique_id g.2.2.2.1 i j k⟩
end Dogma.Injury.Restitution
