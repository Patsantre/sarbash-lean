import Dogma.ExchangeTitle
import Dogma.CessionConsent

set_option autoImplicit false




namespace Dogma.Cession.Regime

open Exchange

structure Papers where
  right : Right
  signing : Move
  contract : Deal
  priceKey : Key
  consent : Bargain

  offer : Option Intention
  assent : Option Intention

def Papers.ofFile (x : File) : Papers :=
  ⟨x.right,x.m,x.contract,x.priceKey,x.consent,some x.offer,x.assent⟩

def Papers.file (p : Papers) (i : Intention) : File :=
  ⟨p.right,p.signing,p.contract,p.priceKey,p.consent,i,p.assent⟩

inductive Clause where
  | immediate
  | notBefore (date : Moment)
  | act (voices : Bargains.Voices) (pos : Nat)
  | fullPrice

structure Facts where
  voices : Bargains.Voices
  cut : Moment
  seen : Moment
  review : Review
  giftBan : Bool
  voidBasis : Bool
  approvals : Votes.Facts
  reading : Return.Test
  prices : Entries := []
  costs : List Return.Cost := []
  pact : Option Clause := none

  law : Option Moment := none

inductive Stop where
  | unpriced | otherKind | voidBasis | giftBan | noAgreement | badLedger | chronology
  deriving DecidableEq, Repr



def prepare (p : Papers) (h : Facts) : Except Stop File :=
  match p.offer with
  | none => .error .unpriced
  | some i =>
    let x := p.file i
    if !cash x then .error .otherKind
    else if h.voidBasis then .error .voidBasis
    else if i == .gift && h.giftBan then .error .giftBan
    else if !(Bargains.joint h.voices == some x.m.date.day && formal x h.cut)
      then .error .noAgreement
    else if !valid x h.cut h.prices then .error .badLedger
    else if !h.cut.through h.seen then .error .chronology
    else .ok x

def Assent (h : Facts) (a : Nat) :=
  ∃ g t, h.voices.give = some g ∧ h.voices.take = some t ∧ max g t = a



def DealTerms (x : File) (h : Facts) :=
  (x.offer = .gift ∧ h.giftBan = false ∧ h.prices = []) ∨
  ∃ k n d, x.offer = .sale k n d ∧ 0 < n ∧ x.m.date.through d = true ∧
    Trace.Admissible h.prices ∧
    ∀ e ∈ h.prices, e.uid ≠ x.m.id ∧ x.m.date.through e.time = true ∧
      e.time.through h.cut = true ∧ Qualifies (obligation x (.money k) n d).bond e

def Proper (x : File) (h : Facts) :=
  h.voidBasis = false ∧ Assent h x.m.date.day ∧ Formed x h.cut ∧
  DealTerms x h ∧
  (∀ z, term x = some z → ∃ a, Received z.bond h.cut h.prices a ∧ a ≤ z.bond.units) ∧
  h.cut.through h.seen = true

theorem proper_iff (x h) :
    Proper x h ↔ cash x = true ∧ h.voidBasis = false ∧
      (x.offer = .gift → h.giftBan = false) ∧
      Bargains.joint h.voices = some x.m.date.day ∧
      valid x h.cut h.prices = true ∧ h.cut.through h.seen = true := by
  have empty (ps : Entries) : ps.isEmpty = true ↔ ps = [] := by cases ps <;> simp [List.isEmpty]
  cases e : x.offer <;>
    simp [Proper,DealTerms,Assent,Bargains.assent,cash,valid,formed_iff,
      term,e,entries_iff,← received_iff,obligation,empty,and_assoc,and_left_comm,and_comm]

theorem prepareFile_iff (x h) :
    prepare (.ofFile x) h = .ok x ↔ Proper x h := by
  rw [proper_iff]
  have eta : (Papers.ofFile x).file x.offer = x := rfl
  have offerEq : (Papers.ofFile x).offer = some x.offer := rfl
  simp only [prepare,offerEq,eta]
  have ok : valid x h.cut h.prices = true → formal x h.cut = true :=
    fun a => ((Bool.and_eq_true ..).mp a).1
  have err (a : Bool) (e : Stop) (b : Except Stop File) :
      (if a then Except.error e else b) = .ok x ↔ a = false ∧ b = .ok x := by
    cases a <;> simp
  simp only [err]
  simp only [Bool.not_eq_false',Bool.and_eq_true,beq_iff_eq,
    Bool.and_eq_false_imp, and_true]
  constructor
  · rintro ⟨a,b,c,⟨d,_⟩,f,g⟩
    exact ⟨a,b,c,d,f,g⟩
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨a,b,c,⟨d,ok f⟩,f,g⟩

theorem prepare_iff (p h x) :
    prepare p h = .ok x ↔ p = .ofFile x ∧ Proper x h := by
  constructor
  · intro ok
    have same : p = .ofFile x := by
      cases p with
      | mk r m c k b o a =>
        cases o <;> simp only [prepare] at ok
        repeat' first | contradiction | split at ok
        cases ok
        rfl
    exact ⟨same,(prepareFile_iff ..).mp (same ▸ ok)⟩
  · rintro ⟨rfl,a⟩
    exact (prepareFile_iff ..).mpr a



def promised (x : File) : Demand := ⟨x.m.next,x.m.old,.doAct,.right x.m.key,x.right.b.units⟩

def Mutual (x : File) (forward : Demand) (reverse : Option Term) :=
  forward = ⟨x.m.next,x.m.old,.doAct,.right x.m.key,x.right.b.units⟩ ∧
  ((x.offer = .gift ∧ reverse = none) ∨
   ∃ k n d, x.offer = .sale k n d ∧ reverse = some
     ⟨⟨x.priceKey,x.contract,x.m.id,.agreement,x.m.next,x.m.old,.doAct,.money k,n⟩,d⟩)

theorem mutual_iff {x h} (a : Proper x h) (f r) :
    (promised x = f ∧ term x = r) ↔ Mutual x f r := by
  have b := ((proper_iff ..).mp a).1
  cases e : x.offer <;> simp [Mutual,promised,term,e,obligation,cash,and_assoc,eq_comm] at b ⊢

end Dogma.Cession.Regime
