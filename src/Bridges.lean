import Call
import Versions
import BR2Bridge
import SuretyBridge
import LedgerBridge

set_option autoImplicit false
namespace Life.Model


theorem modesR2 (a : Answer) {c : Transfer.Clauses} (comp : a.transfer.comparison? = some c) :
    Transfer.BusinessGround a.transfer c ∧
    (c.contextual,c.printed) =
      SarbashR2.pair2755 c.subsidiary (SarbashR2.effective2755 c.offered c.refused) ∧
    (c.residual,c.cautious) = (BoundaryC.M2761.positive c.offered c.refused c.subsidiary,
      BoundaryC.M2761.rival c.offered c.refused c.subsidiary) ∧
    c.narrow = R2Extension.narrow c.subsidiary c.offered c.refused ∧
    criterion a = R2Extension.enlarged c.subsidiary c.offered c.refused := by
  obtain ⟨_,g,_,_,pair,old,new⟩ :=
    Transfer.Bridge.comparisonR2 a.h (params a.rules a.h.asOf) c comp
  exact ⟨g,pair,(Transfer.Bridge.readingsR2 c).2.2.1,old,by simp [criterion,comp,new]⟩

theorem historyBoundary (a : Answer) :
    Transfer.Loss a.transfer ↔ Transfer.Ready a.transfer ∧
      ∃ pact, a.transfer.evidence.pacts.head? = some pact ∧
        pact.route = .creditorAndIncoming ∧ a.h.terms.business = true ∧
        pact.subsidiary = false ∧ pact.offered = true ∧ Transfer.EffectiveDecline a.h pact :=
  Transfer.historyLossIff _ _



theorem coverR2 {i : Input} {a : Answer} (d : Derivation i a)
    (domain : a.security.comparable1865 = true)
    {v e k : Bool} (b : a.transfer.oldCoverRefusal? = some v)
    (ended : a.security.windowOver = some e) (approved : a.security.approval.valid = some k) :
    v = Surety.declined a.security.facts ∧
    oldCover a = some (Surety.Bridge.choose a.rules.reading.old (SarbashR2.pair1865 v true e k)) ∧
    ∃ c, a.transfer.comparison? = some c ∧
      SarbashR2.oldCover ⟨c.subsidiary,c.offered,c.refused,true,e,k⟩ =
        some (.M1865 v true e k) := by
  obtain ⟨c,hc,exit,old⟩ := Transfer.Bridge.oldInputR2 _ _ true e k b
  have result := Surety.Bridge.event1865 d.cover domain ended approved
  have same : v = Surety.declined a.security.facts := by
    obtain ⟨frame,_,hf⟩ := Surety.evaluated d.cover
    rw [hf] at domain ⊢
    change Surety.comparable1865 a.h (facts a.h a.rules a.book true) frame = true at domain
    change v = Surety.declined frame
    unfold Surety.comparable1865 at domain
    split at domain
    · rename_i ag start left eff
      have fromB := (unknownLeft a.transfer ag start (some left) eff).2.trans exit
      simp only [Bool.and_eq_true] at domain
      have consistent := domain.1.1.1.2
      cases v <;> cases left <;> simp_all
    · contradiction
  exact ⟨same,by rw [same]; exact result,c,hc,old⟩

def BinaryWays (m : Surety.Remedies) (o b z : Bool) : Prop :=
  m.offset = Surety.Bridge.allOrNone o ∧ m.debit = Surety.Bridge.allOrNone b ∧ m.special = some z

theorem barrierFromSnapshot {h : History} {p : Surety.Premises} {f : Surety.Frame}
    {who : Person} {o b z : Bool} (known : BinaryWays (Surety.remedies h p f who) o b z) :
    (Surety.remedies h p f who).bar =
      Surety.obstacle (Surety.Bridge.allOrNone o) (Surety.Bridge.allOrNone b) (some z) := by
  obtain ⟨x,y,w⟩ := known
  rw [← x,← y,← w]
  simp only [Surety.remedies,Id.run,bind,pure]
  repeat' first | rfl | split

theorem firstStage {h : History} {p : Surety.Premises} {f : Surety.Frame}
    {who : Person} {r s : Bool} (clock : p.reading.reply = .receipt)
    (got : (Surety.response h.asOf p f who).received = some true)
    (denied : (Surety.response h.asOf p f who).refusal = some r)
    (late : (Surety.response h.asOf p f who).noReceiptInTime = some s) :
    (Surety.response h.asOf p f who).ground = Surety.either (some r) (some s) := by
  simp only [Surety.response] at got denied late ⊢
  split at got
  · contradiction
  next relevant =>
    simp only [relevant,↓reduceIte,clock] at got denied late ⊢
    rw [got,denied,late]; rfl


theorem accessR2 {i : Input} {a : Answer} (d : Derivation i a)
    {x : Surety.Position} (sideOf : x = a.security.original ∨ x = a.security.incoming)
    {r s o b z : Bool} (clock : a.rules.reading.reply = .receipt)
    (got : x.response.received = some true) (denied : x.response.refusal = some r)
    (late : x.response.noReceiptInTime = some s) (known : BinaryWays x.remedies o b z) :
    (x.together.value,x.isolated.value) =
      (some (SarbashR2.pair1628 true r s o b z).1,some (SarbashR2.pair1628 true r s o b z).2) ∧
    (x.together.value ≠ x.isolated.value ↔ SarbashR2.split1628 true r s o b z = true) := by
  obtain ⟨v,_,hv⟩ := Surety.evaluated d.cover
  let p := facts a.h a.rules a.book true
  have resp : x.response = Surety.response a.h.asOf p v x.person := by
    rw [hv] at sideOf; rcases sideOf with rfl | rfl <;> rfl
  have ways : x.remedies = Surety.remedies a.h p v x.person := by
    rw [hv] at sideOf; rcases sideOf with rfl | rfl <;> rfl
  have g : (x.together.value,x.isolated.value) =
      Surety.Bridge.stages x.response.ground x.remedies.bar := by
    rw [hv] at sideOf; rcases sideOf with rfl | rfl <;> rfl
  rw [resp] at got denied late g
  rw [ways] at known g
  have result := Surety.Bridge.filters1628 true r s o b z
  rw [firstStage (h := a.h) (p := p) clock got denied late,barrierFromSnapshot known] at g
  have pair := g.trans result
  refine ⟨pair,?_⟩
  obtain ⟨x₁,x₂⟩ := Prod.mk.inj pair
  rw [x₁,x₂,← SarbashR2.diff1628]
  simp

theorem balanceR2 {i : Input} {a : Answer} (d : Derivation i a)
    (solid : a.transfer.mode? = some .solidary) :
    a.original.asPrimary = some (B.M1140.score ⟨a.h.terms.principal,a.book.credited,true⟩ false) ∧
    a.incoming.asPrimary = some a.book.remaining ∧
    (a.book.remaining ≠ B.M1140.score ⟨a.h.terms.principal,a.book.credited,true⟩ true ↔
      0 < a.book.credited) := by
  have both : a.transfer.original = some true ∧ a.transfer.incoming = some true := by
    unfold Transfer.Result.mode? at solid
    split at solid
    · next c phase =>
      simp [Transfer.Result.original,Transfer.Result.incoming,Transfer.Result.active,phase,
        Option.some.inj solid]
    · contradiction
  obtain ⟨old,delta⟩ := Ledger.Bridge.solid_1140 d.money
  refine ⟨?_,?_,delta⟩ <;>
    simp [Answer.original,Answer.incoming,ordinaryD,liability,solid,both.1,both.2,← old] <;>
    exact Eq.symm



theorem internalR2 {i : Input} {a : Answer} (d : Derivation i a)
    {id : EventId} {l : Ledger.Line} {n x : Nat}
    (source : a.book.lookup id = some l)
    (share : fits a.h a.rules l .equalPair = true)
    (special : fits a.h a.rules l (.incomingRight (2*n) true) = true)
    (business : a.h.terms.business = true)
    (different : a.h.terms.incoming ≠ a.h.terms.original)
    (paid : l.event.fact = .paid a.h.terms.incoming a.h.terms.creditor a.h.terms.original x)
    (expense : l.bearer = some a.h.terms.incoming)
    (full : a.book.remaining = 0) (alone : a.book.credited = l.credited)
    (size : l.credited = 2*n) (pos : 0 < n) :
    a.review id .equalPair = Ledger.review a.book id (some .equalPair) ∧
    a.review id (.incomingRight (2*n) true) = Ledger.review a.book id (some (.incomingRight (2*n) true)) ∧
    Ledger.Bridge.awards (Ledger.entitlement a.book.terms a.book l (.incomingRight (2*n) true))
      a.h.terms.original (2*n) = BoundaryC.M2768B.positive true false ∧
    Ledger.Bridge.awards (Ledger.entitlement a.book.terms a.book l .equalPair)
      a.h.terms.original (2*n) = BoundaryC.M2768B.rival true false := by
  refine ⟨by simp [Answer.review,review,source,share],
    by simp [Answer.review,review,source,special],?_⟩
  rw [Ledger.fixed_terms d.money]
  exact Ledger.Bridge.whole_2768B business different paid expense full alone size pos

end Life.Model
