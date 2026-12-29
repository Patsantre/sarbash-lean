import Dogma.GuaranteePrincipalFile
import Dogma.GuaranteeRegister
import Dogma.GuaranteeBridge
import Dogma.GuaranteePauseFinish



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Docket
open Review.Principal (Text body)
open Guarantee.Ledger (History)

inductive Topic where
  | demand (copy : Text)
  | annex (position : Nat) (copy : Call.Annexure)
  | supplement (packet position : Nat) (copy : Call.Annexure)
  | event (id : Key)
  | debt (right : Key) (debtor : Person)
  | performance (right : Key) (debtor holder : Person) (noObjections : Bool)
  deriving DecidableEq

def kind : Topic → Ground
  | .demand _ | .annex _ _ | .supplement _ _ _ => .paper
  | .event _ => .trigger
  | .debt _ _ => .validity
  | .performance _ _ _ _ => .acceptance

structure Indication where
  doc : Key
  request : Key
  topic : Topic
  positive : Bool
  known : Moment
  reasonable : Option Bool
  confirmed : Option Bool
  deriving DecidableEq

structure Case where
  g : Undertaking
  p : Call.Rule
  face : Nat
  f : Call.Request
  others : Register.Docket
  paid : History
  start : Moment
  duration : Nat
  release : Option Moment
  signs : List Indication

def fromLater (x : Case) (i j : Nat) (a : Call.Annexure) :=
  (x.f.additions.get? i).any fun p =>
    p.accompaniesRequest==some true && p.annexes.get? j==some a &&
    match Review.Principal.arrival .actual x.g x.start x.f.main.demand p with
    | .arrived r => r.earlier x.start
    | _ => false

theorem later_iff (x i j a) : fromLater x i j a=true ↔ ∃ p,
    x.f.additions.get? i=some p ∧ p.accompaniesRequest=some true ∧ p.annexes.get? j=some a ∧
    ∃ r, Review.Principal.Received .actual x.g x.start x.f.main.demand p r ∧
      r.earlier x.start=true := by
  simp only [fromLater,←Review.Principal.arrival_iff]
  cases x.f.additions.get? i with
  | none => simp [Option.any]
  | some p => cases h : Review.Principal.arrival .actual x.g x.start x.f.main.demand p <;>
      simp [Option.any,h,and_assoc]

def fit (x : Case) : Topic → Bool
  | .demand a => a==body x.f
  | .annex i a => x.f.main.annexes.get? i==some a
  | .supplement i j a => fromLater x i j a
  | .event k => k==x.g.trigger
  | .debt k p => k==x.g.secured && p==x.g.parties.principal
  | .performance k p b quiet =>
    k==x.g.secured && p==x.g.parties.principal && b==x.g.parties.named && quiet

def relevant (x : Case) (s : Indication) :=
  x.g.id==s.doc && x.f.main.demand==s.request && fit x s.topic

def Relates (x : Case) (s : Indication) :=
  x.g.id=s.doc ∧ x.f.main.demand=s.request ∧
  match s.topic with
  | .demand a => a=body x.f
  | .annex i a => x.f.main.annexes.get? i=some a
  | .supplement i j a => fromLater x i j a=true
  | .event k => k=x.g.trigger
  | .debt k p => k=x.g.secured ∧ p=x.g.parties.principal
  | .performance k p b quiet =>
    k=x.g.secured ∧ p=x.g.parties.principal ∧ b=x.g.parties.named ∧ quiet=true

theorem relates_iff (x s) : relevant x s=true ↔ Relates x s := by
  cases k : s.topic <;> simp [relevant,Relates,k,fit,and_assoc]

def basis (s : Indication) : Basis :=
  ⟨kind s.topic,s.positive,s.known,s.reasonable,s.confirmed⟩
def suspension (x : Case) : Suspension :=
  ⟨x.start,x.duration,x.release,(x.signs.filter (relevant x)).map basis⟩

def justified (x : Case) := support .enumerated .now x.start (suspension x).grounds
def Reasonable (x : Case) (s : Indication) :=
  Relates x s ∧ s.known.through x.start=true ∧ s.reasonable=some true ∧
    (((kind s.topic=.paper ∨ kind s.topic=.trigger ∨ kind s.topic=.validity) ∧ s.positive=false) ∨
      (kind s.topic=.acceptance ∧ s.positive=true))

theorem justified_iff (x) : justified x=.yes ↔ ∃ s ∈ x.signs, Reasonable x s := by
  rw [justified,support_iff]
  simp only [suspension,List.mem_map,List.mem_filter,relates_iff]
  constructor
  · rintro ⟨_,⟨s,⟨m,r⟩,rfl⟩,u,w,p,_⟩
    exact ⟨s,m,r,w,p,(sign_iff ..).mp u⟩
  · rintro ⟨s,m,r,w,p,u⟩
    exact ⟨basis s,⟨s,⟨m,r⟩,rfl⟩,(sign_iff ..).mpr u,w,p,.inl True.intro⟩



theorem initial (x) : granted .enumerated .now (suspension x)=true ↔
    (∃ s ∈ x.signs, Reasonable x s) ∧ 0<x.duration ∧ x.duration≤7 := by
  rw [←justified_iff]
  simp [granted,justified,suspension,and_assoc]

def ledger (x : Case) := x.paid.filter (fun e => e.time.through x.start)
def account (x : Case) :=
  Register.discharge x.g x.p x.face x.f x.others x.start (ledger x)
def pending (x : Case) :=
  Unified.monetary x.g.object &&
  (Review.arrived x.f).any (fun a => (Review.point a).earlier x.start &&
    Review.Principal.arrival .actual x.g x.start x.f.main.demand x.f.main==.arrived (Review.point a)) &&
  decide (0<x.duration ∧ x.duration≤7) &&
  x.release.all (fun t => x.start.earlier t) &&
  x.g.parties.principal != x.g.parties.named && x.g.parties.principal != x.g.parties.guarantor &&
  x.g.parties.named != x.g.parties.guarantor &&
  (ledger x).all (fun y => !Ledger.allowed x.g x.start y || y.time.earlier x.start)

def AtIssue (x : Case) :=
  (∃ c, x.g.object=.money c) ∧
  (∃ a, Review.arrived x.f=some a ∧ (Review.point a).earlier x.start=true ∧
    Review.Principal.Received .actual x.g x.start x.f.main.demand x.f.main (Review.point a)) ∧
  0<x.duration ∧ x.duration≤7 ∧ (∀ t, x.release=some t → x.start.earlier t=true) ∧
  x.g.parties.principal≠x.g.parties.named ∧ x.g.parties.principal≠x.g.parties.guarantor ∧
  x.g.parties.named≠x.g.parties.guarantor ∧
  (∀ e ∈ ledger x, Ledger.allowed x.g x.start e=false ∨ e.time.earlier x.start=true)
theorem pending_iff (x) : pending x=true ↔ AtIssue x := by
  cases a : Review.arrived x.f <;> cases u : x.release <;>
    simp [pending,AtIssue,Unified.currency,a,u,Option.any,Option.all,Review.Principal.arrival_iff,List.all_eq_true,and_assoc]

def assess (x : Case) :=
  (account x).bind fun z =>
    if pending x && decide (0<z.onDemand) then some (justified x,z.onDemand) else none

theorem assessed (x r n) : assess x=some (r,n) ↔
    AtIssue x ∧ 0<n ∧ justified x=r ∧ ∃ z, account x=some z ∧ z.onDemand=n := by
  simp only [assess,Option.bind_eq_some]
  constructor
  · rintro ⟨z,g,t⟩
    split at t
    · rename_i h
      rw [Bool.and_eq_true,pending_iff,decide_eq_true_eq] at h
      cases t
      exact ⟨h.1,h.2,rfl,z,g,rfl⟩
    · cases t
  · rintro ⟨w,p,rfl,z,g,rfl⟩
    exact ⟨z,g,by simp [pending_iff,w,p]⟩

theorem permissible (x n) : assess x=some (.yes,n) ↔
    AtIssue x ∧ 0<n ∧ (∃ s ∈ x.signs, Reasonable x s) ∧
    ∃ z, account x=some z ∧ z.onDemand=n := by rw [assessed,justified_iff]

theorem unpaid {x r n} (h : assess x=some (r,n)) :
    n+Ledger.total (Ledger.allowed x.g x.start) (ledger x)≤x.face ∧
    n+Ledger.total (Ledger.applyTo x.g x.f.main.demand x.start) (ledger x)≤x.f.requested := by
  obtain ⟨_,_,_,z,g,rfl⟩ := (assessed ..).mp h
  exact (Register.funded _ _ _ _ _ _ _ _ g).2

theorem funds (x r n) (h : assess x=some (r,n)) :
    ∃ c, x.g.object=.money c ∧
      (∀ f ∈ x.f::x.others, f.subject=.money c) ∧
      (∀ e ∈ ledger x, Ledger.allowed x.g x.start e=true →
        e.what.asset=.money c ∧ e.what.received=true ∧ e.time.earlier x.start=true) := by
  obtain ⟨a,_,_,z,g,_⟩ := (assessed ..).mp h
  obtain ⟨c,k⟩ := a.1
  have all := ((Register.discharge_iff ..).mp g).1.2.2.1
  refine ⟨c,k,fun f m => (all f m).2.1.trans k,?_⟩
  intro e m u
  have w := (Ledger.post_iff x.g e.what.call x.start e).mp (by simp [Ledger.applyTo,u])
  have i := a.2.2.2.2.2.2.2.2 e m
  exact ⟨w.2.2.2.1.trans k,w.2.2.2.2.1,i.resolve_left (by simp [u])⟩

theorem informed (x r n) (h : assess x=some (r,n)) :
    ∃ a, Review.arrived x.f=some a ∧ (Review.point a).earlier x.start=true ∧
    Review.Principal.Received .actual x.g x.start x.f.main.demand x.f.main (Review.point a) :=
  ((assessed ..).mp h).1.2.1



def periodOpen (x : Case) (t : Moment) :=
  (assess x).any (fun z => z.1==Support.yes && running (suspension x) t)

theorem clock (x t) : periodOpen x t=true ↔
    (∃ n, assess x=some (.yes,n)) ∧ x.start.through t=true ∧
    t.earlier (resume (suspension x))=true ∧ (∀ a, x.release=some a → t.earlier a=true) := by
  cases h : assess x with
  | none => simp [periodOpen,h,Option.any]
  | some z =>
    obtain ⟨r,n⟩ := z
    change assess x=some (r,n) at h
    simp [periodOpen,h,Option.any,running]
    cases k : x.release <;> simp [suspension,Option.all,k,and_assoc]

theorem stop {x t} (h : periodOpen x t=true) : t.day≤x.start.day+7 := by
  have u := ((clock ..).mp h).2.2.1
  simp only [Moment.before_iff,resume,suspension] at u
  omega

end Dogma.Guarantee.Pause.Docket
