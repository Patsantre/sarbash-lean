import Dogma.ReactionCases


set_option autoImplicit false
namespace Dogma.Exchange

theorem reserved_iff (a : Case) (v : Option Choice) (t : Moment) (risk : Bool) :
    change a v t risk = .reserved ↔
    ∃ e, v = some e ∧ e.action = .suspend ∧ effective a e t risk = true := by
  cases v with
  | none => simp [change]
  | some e => cases h : e.action <;> cases w : effective a e t risk <;> simp [change,h,w]

theorem waiting (a : Case) (v : Choice) (t : Moment) (risk thenRisk : Bool)
    (held : v.action = .suspend) (ok : effective a v t risk = true)
    (received : afterFull a.p a.xs t = true) :
    change a (some v) t risk = .reserved ∧ change a (some v) t risk ≠ .dissolved ∧
    available a a.p.second.debtor .suspend t thenRisk = false := by
  have fact := (reserved_iff a (some v) t risk).mpr ⟨v,rfl,held,ok⟩
  refine ⟨fact,by simp [fact],?_⟩
  obtain ⟨_,_,pos,n,full,size⟩ := (after_iff _ _ _).mp received
  cases w : available a a.p.second.debtor .suspend t thenRisk with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,_,_,empty,_⟩ := (available_iff _ _ _ _ _).mp w
    have h := (received_iff _ _ _ _).mpr full
    have k := (received_iff _ _ _ _).mpr empty
    omega

theorem beforeDue (a : Case) (t : Moment) (early : a.due.earlier t = false)
    (risk : Bool) (pairing : Linked a.p) (history : Trace.Admissible a.xs)
    (first : 0 < a.p.first.units) (second : 0 < a.p.second.units)
    (limit : a.p.second.units ≤ ceiling a.law.abandon a.p.second.units)
    (own : Received a.p.second t a.xs 0)
    (noneYet : Received a.p.first t a.xs 0) :
    available a a.p.second.debtor .abandon t risk = risk := by
  cases risk with
  | true =>
    exact (available_iff _ _ _ _ _).mpr
      ⟨pairing,rfl,history,first,second,own,limit,noneYet,Or.inr rfl⟩
  | false =>
    cases h : available a a.p.second.debtor .abandon t false with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := (available_iff _ _ _ _ _).mp h
      simp [early] at bad

theorem legalLimit (a : Case) (who : Person) (r : Remedy) (t : Moment)
    (risk : Bool) (n : Nat) (law : (cap a.law r).mandatory = some n)
    (below : n < a.p.second.units) : available a who r t risk = false := by
  cases h : available a who r t risk with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,_,le,_,_⟩ := (available_iff _ _ _ _ _).mp h
    have k := ((ceiling_iff _ _ _).mp le).2 n law
    omega

namespace Trials

def later := {ordinary with xs:=[sent (goods 4) 4 10 ⟨2,2⟩]}
def reverseLimit := {ordinary with law:={suspend:=ban}}

theorem laterSupply :
    available later 1 .suspend cutoff false = true ∧
    afterFull later.p later.xs cutoff = false ∧
    afterFull later.p later.xs ⟨2,2⟩ = true ∧
    change later (some (chosen .suspend)) ⟨2,2⟩ false = .reserved ∧
    available later 1 .suspend ⟨2,2⟩ false = false ∧
    change later (some (chosen .abandon)) ⟨2,2⟩ false = .dissolved ∧
    change later none ⟨2,2⟩ false = .unchanged ∧
    available reverseLimit 1 .suspend cutoff false = false ∧
    available reverseLimit 1 .abandon cutoff false = true := by decide

theorem equipment (x : Accident) :
    science x 1 = true ↔ x.uniqueEquipment = true ∧ x.destroyed = true ∧
      x.notReplaceableInTime = true ∧ x.knownToCustomer = true := by
  have h : science x 1 = apparent x :=
    beforeDue project cutoff (by decide) (apparent x)
      ((pair_iff _).mp (by decide)) ((Trace.ordered_iff _).mp (by decide)) (by decide) (by decide)
      (by decide) ((received_iff _ _ _ _).mp (by decide)) ((received_iff _ _ _ _).mp (by decide))
  rw [h,apparent_iff]

end Trials
end Dogma.Exchange
