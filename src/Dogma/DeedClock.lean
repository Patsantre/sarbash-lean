import Dogma.DeedEvidentiaryLaw




set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Cession.Bargains.Deed.Clock
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime

abbrev Asset := Future.Right Key Person Object
abbrev Price := Consideration Object

def ordinary (q : Query) :=
  match q.path with
  | .book => true
  | .price _ => false

def sameForm (b : Sale) (q : Query) :=
  match q.view with
  | .each => true
  | .last => (b.actForm q.id).isNone

def eligible (b : Sale) (q : Query) (r : Asset) :=
  normal b q && ordinary q && b.contract.closing == .separateAct q.doc &&
    r.claim.id == q.id && sameForm b q && (b.upstream q.id).isNone

def Domain (b : Sale) (q : Query) (r : Asset) :=
  Normal b q ∧ q.path = .book ∧ b.contract.closing = .separateAct q.doc ∧
  r.claim.id = q.id ∧ (q.view = .last → b.actForm q.id = none) ∧ b.upstream q.id = none

theorem eligible_iff (b q r) : eligible b q r = true ↔ Domain b q r := by
  have nil {α : Type} (a : Option α) : a.isNone = true ↔ a = none := by cases a <;> simp
  cases v : q.view <;> cases p : q.path <;>
    simp [eligible,Domain,ordinary,sameForm,v,p,normal_iff,nil,and_assoc]

def wait : Option Stamp → Future.Clock Key
  | none => .awaitingCondition
  | some d => .notBefore d

def asBook (b : Sale) (q : Query) (d : Option Stamp) : Sale :=
  match q.view with
  | .each => b
  | .last => {b with contract:={b.contract with closing:=.underContract (wait d)}}

theorem actual (b q d) :
    (asBook b q d).facts = b.facts ∧ (asBook b q d).history = b.history ∧
    (asBook b q d).rights = b.rights ∧ (asBook b q d).limits = b.limits ∧
    (asBook b q d).contract.basis = b.contract.basis := by
  cases v : q.view <;> simp [asBook,v]

theorem eachUnchanged (b q d) (h : q.view = .each) : asBook b q d = b := by
  simp [asBook,h]

theorem lastRelease (b q d a p) (h : q.view = .last) (m : Normal b q) :
    (asBook b q d).contract.release b.facts q.id a q.cut q.seen p =
      .ok ⟨.contract,wait d⟩ := by
  simp [asBook,h,Contract.release,m.2.2.1]
  rfl

def chosen (r : Asset) (d : Option Stamp) : Future.Stage → Bool
  | .identified _ t => d.any fun u => t == Future.later r.available u
  | _ => true

theorem chosen_iff (r d stage) : chosen r d stage = true ↔
    ∀ k t, stage = .identified k t → ∃ u, d = some u ∧ t = Future.later r.available u := by
  cases stage <;> cases d <;> simp [chosen,Option.any]

def mark : Option Stamp → Instrument
  | some _ => .bilateralAct
  | none => .waitingForAct

structure Answer where
  signed : Stamp
  deed : Option Stamp
  consideration : Option Price
  pos : Row

def record (a : Stamp) (d : Option Stamp) (s : Extract) (p : Row) : Answer :=
  ⟨a,d,s.consideration,{p with instrument:=some (mark d)}⟩

def output (b : Sale) (q : Query) (r : Asset) (a : Stamp) (d : Option Stamp) := do
  let s ← extract (asBook b q d) q.cut q.seen .book
  let p ← row s q.id
  if decide (s.ground = Bargain.Ground.binding a) && chosen r d p.stage then some (record a d s p) else none

def evaluate (b : Sale) (q : Query) : Option Answer :=
  match b.rights, b.opening q.cut q.seen with
  | [r], .ok (.binding a,some _) =>
    if eligible b q r then output b q r a (date b q a) else none
  | _, _ => none

def Valid (b : Sale) (q : Query) (r : Asset) (a : Stamp) (d : Option Stamp) (z : Answer) :=
  ∃ s p, (asBook b q d).atTime q.cut q.seen = .ok s ∧ s.ground = .binding a ∧
    s.positions.filter (fun y => y.right == q.id) = [p] ∧
    (∀ k t, p.stage = .identified k t → ∃ u, d = some u ∧ t = Future.later r.available u) ∧
    z = record a d s p

def AgreementAt (b : Sale) (q : Query) (z : Answer) :=
  ∃ r a p, b.rights = [r] ∧ b.opening q.cut q.seen = .ok (.binding a,some p) ∧
    Domain b q r ∧ Valid b q r a (date b q a) z

theorem output_iff (b q r a d z) : output b q r a d = some z ↔ Valid b q r a d z := by
  unfold output Valid
  simp only [Option.bind_eq_bind,Option.bind_eq_some,extract_iff,Recorded,row_iff]
  constructor
  · rintro ⟨s,m,p,k,h⟩
    split at h
    · rename_i t
      rw [Bool.and_eq_true,decide_eq_true_eq,chosen_iff] at t
      exact ⟨s,p,m,t.1,k,t.2,(Option.some.inj h).symm⟩
    contradiction
  rintro ⟨s,p,m,t,k,h,rfl⟩
  exact ⟨s,m,p,k,if_pos (by rw [Bool.and_eq_true,decide_eq_true_eq,chosen_iff]; exact ⟨t,h⟩)⟩

theorem evaluate_iff (b q z) : evaluate b q = some z ↔ AgreementAt b q z := by
  unfold evaluate AgreementAt
  split
  · rename_i r a p rs op
    rw [rs,op]
    split
    · rename_i h
      simp [output_iff,← eligible_iff,h]
    · rename_i h
      simp [← eligible_iff,h]
  · rename_i no
    constructor
    · intro h; contradiction
    rintro ⟨r,a,p,h,k,_⟩
    exact (no r a p h k).elim

theorem identified {b q z k t} (h : evaluate b q = some z)
    (m : z.pos.stage = .identified k t) :
    ∃ r u, b.rights = [r] ∧ z.deed = some u ∧
      Joint b.contract b.facts.declarations q.doc q.id q.cut (floor q z.signed) u ∧
      UpTo z.signed u ∧ t = Future.later r.available u ∧
      z.pos.instrument = some .bilateralAct := by
  obtain ⟨r,a,_,rs,_,_,s,p,_,_,_,align,rfl⟩ := (evaluate_iff ..).mp h
  obtain ⟨u,e,v⟩ := align k t m
  have j := (date_iff ..).mp e
  exact ⟨r,u,rs,e,j.1,j.2,v,by simp [record,e,mark]⟩

theorem exactDate {b q z k t r} (h : evaluate b q = some z)
    (m : z.pos.stage = .identified k t) (one : b.rights = [r])
    (existsAlready : UpTo r.available z.signed) : z.deed = some t := by
  obtain ⟨u,d,hs,sd,_,g,e,_⟩ := identified h m
  have eq : u = r := by simpa [one] using hs.symm
  subst u
  have earlier := trans existsAlready g
  rw [e]
  rw [time_iff] at earlier
  have l : Future.later r.available d = d := by
    unfold Future.later Obligations.Surety.Moment.before
    split
    · rfl
    · rename_i x
      simp at x
      cases h₁ : r.available
      cases h₂ : d
      simp only [h₁,h₂] at earlier x
      congr <;> omega
  rw [l]
  exact sd

end Dogma.Cession.Bargains.Deed.Clock
