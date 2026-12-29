import Dogma.ExtraOffer
import Dogma.DefaultTime






set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.ExtraOffer
open Actor PersonalOffer

structure Alternative where
  source : Item Delivery
  units : Nat
  tiedToRest : Bool
  deriving Repr, DecidableEq

structure Context where
  rules : List Standard.Rule
  place : Nat
  readyWithHelp : Bool
  alternative : Option Alternative := none

  also : Option (Reply × Nat) := none
  cured : Option Moment := none
  deriving Repr, DecidableEq

def located (t : Tender) (s : Context) :=
  t.frame.proposal.time == t.due && Standard.response .alternative s.rules s.place == .yes

def Located (t : Tender) (s : Context) :=
  t.frame.proposal.time = t.due ∧ Standard.Allowed .alternative s.rules s.place

theorem located_iff (t s) : located t s = true ↔ Located t s := by
  simp [located,Located,Standard.correct_iff]



def detachable (t : Tender) (s : Context) :=
  decide (t.frame.principal.units < t.frame.proposal.what.units) && t.divisible &&
    s.alternative.any fun p => p.source == t.frame.proposal &&
      p.units == t.frame.principal.units && !p.tiedToRest

def Offered (t : Tender) (s : Context) :=
  t.frame.proposal.what.units = t.frame.principal.units ∨
    Over t ∧ t.divisible = true ∧
    ∃ p, s.alternative = some p ∧ p.source = t.frame.proposal ∧
      p.units = t.frame.principal.units ∧ p.tiedToRest = false

def accessible (t : Tender) (s : Context) := inFull t || detachable t s

theorem accessible_iff (t s) : accessible t s = true ↔ Offered t s := by
  cases h : s.alternative <;>
    simp [accessible,inFull,detachable,Offered,Over,h,Option.any,and_assoc]

def includes (t : Tender) (s : Context) (x : Reply) :=
  inFull t || (detachable t s && s.also == some (x,t.frame.principal.units))

def Denied (t : Tender) (s : Context) (x : Reply) :=
  Offered t s ∧ (t.frame.proposal.what.units = t.frame.principal.units ∨
    s.also = some (x,t.frame.principal.units))

theorem includes_iff (t s x) : includes t s x = true ↔ Denied t s x := by
  have k : inFull t = true ↔ t.frame.proposal.what.units = t.frame.principal.units := by simp [inFull]
  rw [Denied,←accessible_iff,←k]
  unfold includes accessible
  cases inFull t <;> cases detachable t s <;> simp



def exactTender (t : Tender) : Tender :=
  let x := t.frame.proposal
  {t with frame := {t.frame with proposal := {x with
    what := {x.what with units := t.frame.principal.units}}}}

variable {a : Ledger} {o : Option File} {f : File} {r : Option Reply} {s : Context}

theorem exact_ready (k : Ready a f) : Ready a {f with t := exactTender f.t} := by
  have pos : 0 < f.t.frame.principal.units := by rw [k.link.1]; exact k.valid.2.2.2.1
  refine ⟨k.valid,k.link,k.order,k.outsider,?_,Nat.le_refl _,k.log⟩
  exact ⟨k.subject.1,k.subject.2.1,k.subject.2.2.1,pos⟩

theorem exact_iff (k : Ready a f) (v : Reading) :
    Commissioned (exactTender f.t).frame ∧
    (Proper (exactTender f.t) ↔ Clear f.t) ∧
    (must v (exactTender f.t) = true ↔ Clear f.t) := by
  have w := exact_ready k
  exact ⟨w.order,(proper_exact w rfl v).2⟩

def duty (v : Reading) (t : Tender) (s : Context) :=
  accessible t s && must v (exactTender t)

theorem duty_iff (k : Ready a f) (v s) :
    duty v f.t s = true ↔ Offered f.t s ∧ Clear f.t := by
  rw [duty,Bool.and_eq_true,accessible_iff,(exact_iff k v).2.2]



def event (t : Tender) (s : Context) : Quality.Event :=
  ⟨t.frame.asDebtor,s.place,false⟩

theorem quantity (k : Ready a f) (l : Located f.t s) :
    (Quality.Exact .alternative ⟨a.principal,f.t.due,s.rules⟩ (event f.t s) ↔
      f.t.frame.proposal.what.units = a.principal.units) ∧
    Quality.Exact .alternative ⟨a.principal,f.t.due,s.rules⟩ (event (exactTender f.t) s) := by
  rw [←k.link.1]
  have t : f.t.frame.proposal.time.through f.t.due = true := by
    simp [Moment.through,l.1]
  have time := (Moment.through_iff ..).mp t
  exact ⟨⟨fun u => u.2.1,fun e => ⟨k.subject,e,time,l.2⟩⟩,
    ⟨(exact_ready k).subject,rfl,time,l.2⟩⟩



def delayCase (f : File) (s : Context) (x : Reply) : DefaultTime.Case :=
  let b := f.t.frame.principal
  let p : DefaultTime.Block :=
    ⟨b.key,b.deal,b.creditor,b.debtor,x.time,s.cured,
      .refusal (event (exactTender f.t) s) (f.t.frame.proposal.time == f.t.due)⟩
  ⟨b,s.rules,f.cut,[],[p],s.readyWithHelp,false⟩

def Still (f : File) (s : Context) :=
  ∀ t, s.cured = some t → f.cut.earlier t = true

theorem delayCase_iff {x} (h : History a o f (some x)) (l : Located f.t s) :
    DefaultTime.creditorLate (delayCase f s x) = true ↔
      s.readyWithHelp = true ∧ Still f s := by
  have time := (directed_reply h).2.1
  have before := (directed_reply h).2.2.2.2.2.2.2.2.1
  have pos : 0 < f.t.frame.principal.units := by
    rw [h.2.1.link.1]; exact h.2.1.valid.2.2.2.1
  have ne : f.t.frame.principal.creditor ≠ f.t.frame.principal.debtor := by
    rw [h.2.1.link.1]; exact Ne.symm h.2.1.valid.1
  have ex : (Quality.inspect .alternative ⟨f.t.frame.principal,x.time,s.rules⟩
        (event (exactTender f.t) s)).conforms = true :=
    (Quality.conformity_iff ..).mpr ⟨(exact_ready h.2.1).subject,rfl,
      (Moment.through_iff ..).mp (by
        change f.t.frame.proposal.time.through x.time = true
        simp [Moment.through,before]),l.2⟩
  have nr : (event (exactTender f.t) s).received = false := rfl
  cases c : s.cured <;>
    simp [delayCase,DefaultTime.creditorLate,DefaultTime.openDebt,volume,Trace.ordered,
      DefaultTime.active,DefaultTime.violation,DefaultTime.independent,DefaultTime.breach,
      DefaultTime.subject,DefaultTime.remaining,Option.all,c,Still,pos,ne,time,l.1,ex,nr]

def late (v : Reading) (f : File) (s : Context) : Option Reply → Bool
  | none => false
  | some x => includes f.t s x && must v (exactTender f.t) &&
      DefaultTime.creditorLate (delayCase f s x)

def Covered (t : Tender) (s : Context) (r : Option Reply) :=
  ∃ x, r = some x ∧ Denied t s x

def Delay (f : File) (s : Context) (r : Option Reply) :=
  Covered f.t s r ∧ Clear f.t ∧ s.readyWithHelp = true ∧ Still f s

theorem late_iff (h : History a o f r) (l : Located f.t s) (v) :
    late v f s r = true ↔ Delay f s r := by
  cases r with
  | none => simp [late,Delay,Covered]
  | some x =>
    simp only [late,Bool.and_eq_true,includes_iff,(exact_iff h.2.1 v).2.2,
      delayCase_iff h l,Delay,Covered]
    simp [and_assoc]



def overall (v : Reading) (m : Measure) (t : Tender) (s : Context) :
    Option Reply → Option Bool
  | none => none
  | some x => if includes t s x && must v (exactTender t) then some false
              else permission (whole m t) false .decline

theorem overall_iff (h : Ready a f) (v m s x) :
    (overall v m f.t s (some x) = some false ↔ Denied f.t s x ∧ Clear f.t) ∧
    (overall v m f.t s (some x) = some true ↔
      (¬Clear f.t ∨ Over f.t ∧ m = .exactOnly) ∧ ¬ (Denied f.t s x ∧ Clear f.t)) ∧
    (overall v m f.t s (some x) = none ↔
      (Clear f.t ∧ Over f.t ∧ m = .reserve) ∧ ¬ (Denied f.t s x ∧ Clear f.t)) := by
  have b := bounds h m
  rw [← b.2.1,← b.2.2]
  have need : whole m f.t = .required → Denied f.t s x ∧ Clear f.t := by
    intro e
    obtain ⟨c,q⟩ := b.1.mp e
    rw [← h.link.1] at q
    exact ⟨⟨.inl q,.inl q⟩,c⟩
  have g : (includes f.t s x && must v (exactTender f.t)) = true ↔ Denied f.t s x ∧ Clear f.t := by
    rw [Bool.and_eq_true,includes_iff,(exact_iff h v).2.2]
  simp only [overall]
  by_cases u : Denied f.t s x ∧ Clear f.t
  · rw [if_pos (g.mpr u)]
    simp [u]
  rw [if_neg (mt g.mp u)]
  cases y : whole m f.t with
  | required => exact (u (need y)).elim
  | mayRefuse | unresolved => simp [permission,u]

end Dogma.Foreign.PartialDefence.Before.ExtraOffer
