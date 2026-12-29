import Dogma.MeansQuestion



set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation

structure Wording where
  sender : Person
  against : Person
  debt : Key
  principalCall : Key
  currency : Key
  amount : Nat
  deriving DecidableEq, Repr

abbrev Demand := Item Wording

def apart (d : Demand) (r : Answer) :=
  r.uid != d.uid && r.time != d.time && r.what.received != some d.time

def different (d : Demand) (e : Offset.Register.Event) :=
  e.time.earlier d.time && d.uid != e.uid &&
    match e.what with
    | .payment _ => true
    | .delivery j _ => d.uid != j

def good (a : Docket) (d : Demand) :=
  let f := a.relation.debt
  let h := visibleHistory a.history d.time
  d.deal == f.deal && d.what.sender == f.creditor && d.what.against == a.relation.additional &&
    d.what.debt == f.key && d.what.principalCall == h.request.uid && f.object == .money d.what.currency &&
    decide (0 < d.what.amount) && d.uid != h.request.uid && h.request.time.earlier d.time &&
    h.answer.all (apart d) && (Offset.Register.through a.entries d.time).all (different d) &&
    !(a.papers d.uid).any (fun e => e.time.through d.time)

def Linked (a : Docket) (d : Demand) :=
  let f := a.relation.debt
  let h := visibleHistory a.history d.time
  d.deal=f.deal ∧ d.what.sender=f.creditor ∧ d.what.against=a.relation.additional ∧
    d.what.debt=f.key ∧ d.what.principalCall=h.request.uid ∧ f.object=.money d.what.currency ∧
    0<d.what.amount ∧ d.uid ≠ h.request.uid ∧ h.request.time.earlier d.time=true ∧
    (∀ r, h.answer=some r → r.uid≠d.uid ∧ r.time≠d.time ∧ r.what.received≠some d.time) ∧
    (∀ e ∈ Offset.Register.through a.entries d.time, different d e=true) ∧
    ¬∃ e, a.papers d.uid=some e ∧ e.time.through d.time=true

theorem good_iff (a d) : good a d=true ↔ Linked a d := by
  cases h : (visibleHistory a.history d.time).answer <;> cases g : a.papers d.uid <;>
    simp [good,Linked,h,g,Option.any,Option.all,List.all_eq_true,apart,and_assoc]

def examine (v : View) (a : Docket) (d : Demand) :=
  if good a d then ask v a d.time d.what.amount else none

theorem examine_iff (v a d e) :
    examine v a d=some e ↔ Linked a d ∧ ∃ rows, consult v a d.time=some rows ∧
      NoGap rows ∧ Evidence.conclude (allAmounts rows) (answerAt d.what.amount)=e := by
  unfold examine
  cases h : good a d with
  | false => simp [←good_iff,h]
  | true =>
    have l := (good_iff ..).mp h
    have pos := l.2.2.2.2.2.2.1
    simp [h,l,ask_iff,pos]

theorem canSeek (v a d e) (h : examine v a d=some e) :
    e.allows true=true ↔ ∃ c n, Permitted v a d.time c n ∧ d.what.amount ≤ n := by
  have ok : ask v a d.time d.what.amount=some e := by
    simpa [examine,(good_iff ..).mpr ((examine_iff ..).mp h).1] using h
  simp [answers v a d.time d.what.amount e ok true,answerAt]

theorem limits (v a d e) (h : examine v a d=some e) (yes : e.allows true=true) :
    d.what.amount ≤ a.relation.bound ∧ ∃ n, HearingAt a d.time n ∧ d.what.amount ≤ n := by
  obtain ⟨c,y,⟨_,_,n,s,x,k,hearing,_,_,course,_,total⟩,le⟩ :=
    (canSeek v a d e h).mp yes
  have step := (same _ _ _ _ _ _ course).2.2.2.2.1
  have pos : 0 < d.what.amount := ((examine_iff ..).mp h).1.2.2.2.2.2.2.1
  rw [← total] at le
  have inside := Nat.le_trans le (Nat.min_le_right _ _)
  exact ⟨Nat.le_trans le (Nat.min_le_left _ _),n,hearing,
    Nat.le_trans ((size _ _ _ _ pos).mp inside).1 step⟩

theorem sequenceRule (v a d e) (h : examine v a d=some e) (yes : e.allows true=true) :
    let who := visibleHistory a.history d.time
    (∃ due, addressed a.relation due d.time who.request=true) ∧
    ((∃ last, who.request.what.deadline=some last ∧ last.earlier d.time=true ∧
       ¬∃ r u, who.answer=some r ∧ r.what.received=some u ∧ u.through last=true) ∨
     (∃ r u, who.answer=some r ∧ r.what.received=some u ∧
       u.earlier d.time=true ∧ d.what.amount ≤ r.what.refused)) := by
  let who := visibleHistory a.history d.time
  obtain ⟨_,n,g,le⟩ := limits v a d e h yes
  obtain ⟨due,_,_,_,_,_,_,_,_,_,_,first,validReply,equal⟩ := g
  rw [←equal] at le
  have bound : schedule .receipt who d.time ≤ who.request.what.amount := by
    unfold schedule
    split
    · exact Nat.le_refl _
    unfold denied
    cases k : who.answer with
    | none => exact Nat.zero_le _
    | some r =>
      have b := ((valid_iff ..).mp (validReply r k)).2.2.2.2.2.1
      change (if r.what.received.any (fun t => t.earlier d.time) then r.what.refused else 0) ≤ _
      split
      · exact b
      · exact Nat.zero_le _
  have pos : 0<d.what.amount := ((examine_iff ..).mp h).1.2.2.2.2.2.2.1
  exact ⟨⟨due,first⟩,(schedule_iff .receipt who d.time d.what.amount
    (Nat.le_trans le bound) pos).mp le⟩

end Dogma.Secondary.Means.Instant.Presentation
