import Dogma.DefaultTime



set_option autoImplicit false
namespace Dogma.Timing.Fixed
open DefaultTime

inductive Authority where | agreement | legislation | custom | ordinary
  deriving DecidableEq, Repr
inductive Span where | date (n : Nat) | days (start last : Nat)
  deriving DecidableEq, Repr

structure Term where
  origin : Authority
  claim : Bond
  span : Span
  deriving DecidableEq, Repr

def window : Span → Window
  | .date n => day n
  | .days a b => ⟨a,b⟩

structure Record where
  claim : Bond
  places : List Standard.Rule
  history : List (Item Delivery)
  complete : Bool
  proposal : Item Delivery
  whereAt : Nat
  deriving DecidableEq, Repr

inductive Reply where | waiting | received | refused
  deriving DecidableEq, Repr

def entry (r : Record) (a : Reply) : Quality.Event :=
  ⟨r.proposal,r.whereAt,a==.received⟩
def file (r : Record) : Case :=
  ⟨r.claim,r.places,r.proposal.time,
    r.history.filter (fun h => h.time.through r.proposal.time),[],true,false⟩
def rest (r : Record) := remaining (file r) r.proposal.time
def punctual (r : Record) (t : Term) :=
  includes (window t.span) r.proposal.time
def refusal (r : Record) (t : Term) : Block :=
  ⟨r.claim.key,r.claim.deal,r.claim.creditor,r.claim.debtor,r.proposal.time,none,
    .refusal (entry r .refused) (punctual r t)⟩
def atReply (r : Record) (t : Term) (a : Reply) : Case :=
  {file r with blocked:=if a=.refused then [refusal r t] else []}

def intact (r : Record) (t : Term) :=
  r.complete && t.claim==r.claim && r.claim.creditor != r.claim.debtor &&
    openDebt (file r) && independent (file r) (refusal r t)
def within (r : Record) (t : Term) :=
  intact r t && timelyTender .alternative (rest r) r.places (window t.span) (entry r .waiting)

theorem basis (r t) : within r t=true ↔
    r.complete=true ∧ t.claim=r.claim ∧ r.claim.creditor≠r.claim.debtor ∧
    Open (file r) ∧ (∀ e∈(file r).paid,e.uid≠r.proposal.uid ∧ e.time≠r.proposal.time) ∧
    (window t.span).start≤r.proposal.time.day ∧ r.proposal.time.day≤(window t.span).last ∧
    Qualifies (rest r) r.proposal ∧ r.proposal.what.units=(rest r).units ∧
    Standard.Allowed .alternative r.places r.whereAt := by
  simp [within,intact,independent,refusal,entry,tender_iff,open_iff,
    List.all_eq_true,and_assoc]

def answer (r : Record) (t : Term) (a : Reply) :=
  if within r t then some ((entry r a).received,creditorLate (atReply r t a)) else none

theorem mora (r t a) (h : within r t=true) :
    creditorLate (atReply r t a)=true ↔ a=.refused := by
  have facts := (basis ..).mp h
  obtain ⟨_,_,ne,o,n,u,v,p,q,j⟩ := facts
  cases a with
  | waiting | received => simp [creditorLate,atReply]
  | refused =>
    refine iff_of_true ((creditor_iff ..).mpr
      ⟨o,rfl,refusal r t,by simp [atReply],?_,?_⟩) rfl
    · exact ⟨rfl,rfl,rfl,rfl,ne,(Moment.through_iff ..).mpr
        (Or.inr ⟨rfl,Nat.le_refl _⟩),by simp [refusal]⟩
    · refine ⟨n,Or.inl ⟨entry r .refused,?_,rfl,p,q,
        Or.inr ⟨rfl,Nat.le_refl _⟩,j⟩⟩
      simp [refusal,punctual,exactly,u,v]

theorem outcome (r t a b c) : answer r t a=some (b,c) ↔
    within r t=true ∧ b=(a==Reply.received) ∧ c=(a==Reply.refused) := by
  cases h : within r t
  · simp [answer,h]
  · have y : creditorLate (atReply r t a)=(a==Reply.refused) := by
      apply Bool.eq_iff_iff.mpr
      rw [mora r t a h,beq_iff_eq]
    simp [answer,h,y,entry,eq_comm]

end Dogma.Timing.Fixed
