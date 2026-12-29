import Dogma.BankLeaves




set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Guarantee.BankLeaves
open Certificate (Paper)
open Obligations.IndependentGuarantee (Case)
open Obligations.IndependentGuarantee.Commencement (Entry)

structure Setting where
  advance : Option Paper
  pact : Option Paper
  assent : Evidence
  interest : Evidence
  voluntary : Evidence
  aim : Evidence
  laterDraft : Option Paper




structure Declaration where
  authors : List Person
  body : Paper
  toWhom : Option Person
  deriving DecidableEq

namespace Act
def conclude (x : Act) (s : Reading) (t : Moment) (a : Setting) : Option Declaration := do
  let d ← x.left s t
  if d.text.issuerKind=.bank ∧ a.voluntary=.yes ∧ a.aim=.yes ∧
      Issuance.interest a.interest=some true
    then some ⟨[x.step.sender],d,d.text.beneficiary⟩ else none

def Declared (x : Act) (s : Reading) (t : Moment) (a : Setting) (y : Declaration) :=
  x.Origin s t y.body ∧ y.body.text.issuerKind=.bank ∧ a.voluntary=.yes ∧ a.aim=.yes ∧
  (a.interest=.yes ∨ a.interest=.unknown) ∧
  y.authors=[x.step.sender] ∧ y.toWhom=y.body.text.beneficiary

theorem reason (v : Evidence) :
    Issuance.interest v=some true ↔ v=.yes ∨ v=.unknown := by
  cases v <;> simp [Issuance.interest]

theorem conclude_iff (x : Act) (s : Reading) (t : Moment) (a : Setting) (y : Declaration) :
    x.conclude s t a=some y ↔ x.Declared s t a y := by
  erw [conclude,Option.bind_eq_some]
  constructor
  · rintro ⟨d,h,k⟩
    split at k
    · next r =>
      obtain rfl := Option.some.inj k
      exact ⟨(left_iff ..).mp h,r.1,r.2.1,r.2.2.1,(reason ..).mp r.2.2.2,rfl,rfl⟩
    · contradiction
  · cases y with
    | mk us d b =>
      simp only [Declared]
      rintro ⟨h,e,v,u,w,rfl,rfl⟩
      exact ⟨d,(left_iff ..).mpr h,if_pos ⟨e,v,u,(reason ..).mpr w⟩⟩

theorem one (x : Act) (s t a y) (h : x.conclude s t a=some y) :
    y.authors=[x.step.sender] ∧ y.body.text.guarantor=some x.step.sender ∧
    y.body.text.writing.medium≠.oral ∧ y.body.text.writing.authenticatedIssuer=some x.step.sender ∧
    (∃ e ∈ x.proof, Certificate.Fits y.body x.step.sender e) := by
  obtain ⟨g,_,_,_,_,w,_⟩ := (conclude_iff ..).mp h
  obtain ⟨_,m,_,i,c,e⟩ := g.2.2.1
  exact ⟨w,i,m,c,e⟩

theorem oneParty (x : Act) (s t a p q r z) :
    x.conclude s t {a with advance:=p,pact:=q,assent:=r,laterDraft:=z} =
      x.conclude s t a := rfl




structure TimeData where
  facts : Case Key Person
  replies : List (Entry Key Person)
  untilDay : Nat
  certain : Key → Nat → Bool

def follow (e : Entry Key Person) :=
  match e.action with
  | .received | .acceptanceDelivered _ | .performed _ => true
  | _ => false

theorem noExit (e : Entry Key Person) (h : follow e=true) :
    e.action≠.dispatched ∧ e.action≠.handedOver := by
  cases g : e.action <;> simp_all [follow]

def clock (x : Act) (s : Reading) (c : TimeData) : Case Key Person :=
  {c.facts with sentOn:=none, issueHistory:=some {entries:=x.step :: (c.replies.filter follow),completeThrough:=some (.endOfDay c.untilDay),designated:=x.persons s}}

def rely (x : Act) (s : Reading) (t : Moment) (c : TimeData) :=
  (x.left s t).map fun d => (d, Intake.Duration.check d.text (x.clock s c) t c.certain)

theorem rely_iff (x : Act) (s t c d n) :
    x.rely s t c=some (d,.measured (.nominal n)) ↔
      x.Origin s t d ∧ Intake.Duration.openFact d.text (x.clock s c) t c.certain=false ∧
      ∃ z, d.text.review=.ok (.independent z) ∧
        ∃ w, (x.clock s c).windowAt z (.atMoment ⟨t.day,t.pos⟩)=.ok (some w) ∧
          w.first ≤ t.day ∧ t.day ≤ w.last ∧ z.issued ≤ t.day ∧
          Settlement.Calculates c.facts.observed t.day z.quantity n := by
  erw [rely,Option.map_eq_some]
  constructor
  · rintro ⟨b,g,e⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    exact ⟨(left_iff ..).mp g,((Intake.Duration.amount ..).mp h).2⟩
  · rintro ⟨g,k⟩
    have back := g.2.2.2.2.2
    exact ⟨d,(left_iff ..).mpr g,Prod.ext rfl
      ((Intake.Duration.amount ..).mpr ⟨back,k⟩)⟩

theorem oneText {x : Act} {s t c y u v a d z}
    (h : x.conclude s t a=some y) (m : x.rely u v c=some (d,z)) :
    y.body=d := by
  obtain ⟨b,k,q⟩ := Option.map_eq_some.mp m
  obtain ⟨rfl,_⟩ := Prod.mk.inj q
  exact immutable ((left_iff ..).mpr ((conclude_iff ..).mp h).1) k
end Act
end Dogma.Guarantee.BankLeaves
