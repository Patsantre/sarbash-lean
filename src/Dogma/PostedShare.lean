import Dogma.AlertDemand
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Personal.Alert.Share
open Transfer Secondary.Warning




def unchanged : Secondary.Warning.Evidence := ⟨false,0,false,false⟩

def assigned (f : File) (a : Fund) (x : Volume.Claim) (lines : Option Papers.Parts)
    (claim : Bond) (t : Moment) : Option Secondary.Warning.Answer := do
  let p ← lines
  let z ← result a t
  let k := atPayment f
  if distinctFile f a && matchesDebt k a z claim && Papers.bound a x p then
    (recover k.p .both .usual t (fragment a a.paid.attributed) k.letters k.joined unchanged).join
  else none

theorem agrees (f a x lines claim t w) : assigned f a x lines claim t=some w ↔
    ∃ p z, lines=some p ∧ result a t=some z ∧ distinctFile f a=true ∧
      matchesDebt (atPayment f) a z claim=true ∧
      Papers.bound a x p=true ∧ w=assignedTo claim a.paid.delivery.uid claim.units := by
  cases lines with
  | none => simp [assigned]
  | some p =>
    cases h : result a t with
    | none => simp [assigned,h]
    | some z =>
      cases k : matchesDebt (atPayment f) a z claim with
      | false => simp [assigned,h,k]
      | true =>
        have m := exactPart _ _ _ _ _ h k .both unchanged rfl
        cases u : distinctFile f a <;> cases e : Papers.bound a x p <;>
          simp [assigned,h,k,e,u,m,Option.join] <;> exact eq_comm

theorem onlyAttributed (f a x lines claim t w) (j : assigned f a x lines claim t=some w) :
    w.route=.assigned ∧ w.basis=a.paid.delivery.uid ∧ w.gross=a.paid.attributed ∧
    w.net=w.gross ∧ w.net≤a.paid.delivery.what.units ∧
    ∃ p z, lines=some p ∧ p.total=w.net ∧ result a t=some z ∧
      z.successor=claim ∧ z.held+w.net=a.primary.b.units := by
  obtain ⟨p,z,r,k,_,h,d,rfl⟩ := (agrees ..).mp j
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨_,_,_,rfl,_⟩ := h
  obtain ⟨_,_,_,_,_,_,m,bal,_⟩ := extent _ _ _ k
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,paid,_⟩,_⟩ := (title ..).mp k
  obtain ⟨_,_,_,_,_,_,_,_,ok⟩ := paid
  exact ⟨rfl,rfl,m,rfl,(by rw [m];exact ok),p,z,r,((Papers.bound_iff ..).mp d).2.2.2.1.trans m.symm,k,rfl,bal⟩




theorem fromChallenge (v w r f d a b p law rules claim t x)
    (h : oppose v w r f d a b p law rules claim t=some x) :
    assigned f a b (some p) claim t=some (assignedTo claim a.paid.delivery.uid claim.units) := by
  obtain ⟨u,g,_,⟨z,e,j⟩,_⟩ := (oppose_iff ..).mp h
  exact (agrees ..).mpr ⟨p,z,rfl,e,u,j,g,rfl⟩

theorem fromDemand (w f d a b p law rules claim t x)
    (h : Demand.consider w f d a b p law rules claim t=some x) :
    assigned f a b (some p) claim t=some (assignedTo claim a.paid.delivery.uid claim.units) := by
  obtain ⟨u,g,_,⟨z,e,j⟩,_⟩ := (Demand.considered ..).mp h
  exact (agrees ..).mpr ⟨p,z,rfl,e,u,j,g,rfl⟩

open Against
def post (f : File) (a : Fund) (q : Option Nat) (b := called) :=
  let ps := q.map fun u => Papers.Parts.mk u 0 0 0 0
  (assigned f a ⟨100,0,0,0,0⟩ ps b ⟨3,1⟩).map fun w => (w.basis,w.route,w.gross,w.net)

theorem creditForty :
    over.paid.delivery.what.units=100 ∧
    post book over (some 40)=some (5,.assigned,40,40) ∧
    post book (credit 40) (some 40)=some (5,.assigned,40,40) ∧
    post book over none=none ∧ post book over (some 100)=none ∧
    post book over (some 40) {called with units:=100}=none ∧
    post book over (some 40) {called with key:=8}=none ∧
    post book (credit 30) (some 40)=none ∧
    post (substitute {original with basis:=.benefit}) over (some 40)=none ∧
    post {book with p:={book.p with callId:=5}} over (some 40)=none ∧
    post {book with joined:=book.joined++book.joined} over (some 40)=none := by
  repeat' first | apply And.intro | rfl

def repeated := {subsequent ⟨5,1⟩ with p:={book.p with suit:=some (5,⟨5,1⟩)}}

theorem later :
    post (subsequent ⟨5,1⟩) over (some 40)=some (5,.assigned,40,40) ∧
    post (subsequent ⟨2,1⟩) over (some 40)=some (5,.assigned,40,40) ∧
    post (subsequent ⟨2,2⟩) over (some 40)=some (5,.assigned,40,40) ∧
    opposeClaim (subsequent ⟨5,1⟩) over=some true ∧
    excludedAfter (subsequent ⟨5,1⟩)=some false ∧
    Demand.Trials.demand (Demand.Trials.cut ⟨2,1⟩)=some false ∧
    post (Demand.Trials.cut ⟨2,1⟩) over (some 40)=some (5,.assigned,40,40) ∧
    post repeated over (some 40)=none ∧ opposeClaim repeated over=none ∧
    Demand.Trials.demand repeated=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Share
