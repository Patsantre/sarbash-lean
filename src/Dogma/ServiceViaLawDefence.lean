import Dogma.ServiceViaLawRights

set_option autoImplicit false

namespace Dogma.ServiceViaLaw
open Replacement InnerGift GiftSeries
open ThirdInKind (Voice Conditions event Plea Timely defence Allowed)

variable {i : Input} {v : Voice} {c : Conditions} {p : Portion}




theorem service_iff {e : Item Delivery} (done : i.completed = some e) (v c p) :
    verified i v c = some p ↔
      ground i v ∧ LimitsMet i.q ∧ Allowed i.q c ∧ Service i.q ∧
      e = i.q.receipt ∧ (event i.q).move.id = e.uid ∧ (event i.q).move.date = e.time ∧
      p = ⟨i.book.principal.creditor,i.book.principal.units - e.what.units,
        {i.book.principal with creditor := e.what.giver, units := e.what.units},
        {i.q.terms with security := related i.q.limits i.q.terms}⟩ := by
  rw [verified_iff]
  apply and_congr_right
  intro g
  have h := ground_accepted g
  have k := h.done
  unfold Evidence at k
  rw [done] at k
  have r : e = i.q.receipt := k.2
  rw [and_iff_right k.1,and_iff_right r,← moved_iff _ _ _ _ _ (paid_bounds _ h.performed).2,
    r,h.receipt,h.debt,moved,paid _ h.performed,
    and_iff_right (show (event i.q).move.id = i.q.f.act.uid from rfl),
    and_iff_right (show (event i.q).move.date = i.q.f.act.time from rfl)]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm



theorem identity (u : verified i v c = some p) :
    p.predecessor = i.book.principal.creditor ∧
    p.acquired = {i.book.principal with creditor := i.q.receipt.what.giver, units := i.q.receipt.what.units} ∧
    p.terms.due = i.q.f.t.due ∧ p.terms.interestTerms = i.q.terms.interestTerms ∧
    p.terms.security = related i.q.limits i.q.terms ∧
    0 < p.acquired.units ∧ p.remaining + p.acquired.units = i.book.principal.units ∧
    p.predecessor ≠ p.acquired.creditor ∧
    balanceAfter i = some ⟨{i.book.principal with units := p.remaining},
      i.book.history ++ [i.q.receipt]⟩ := by
  obtain ⟨g,⟨_,t,_⟩,_,o,n,x,d,j,k⟩ := (verified_iff ..).mp u
  have h := ground_accepted g
  have z : p.remaining + i.q.receipt.what.units = i.book.principal.units := by
    rw [h.receipt,h.debt,← paid _ h.performed]
    exact n
  refine ⟨o.trans (congrArg Bond.creditor h.debt.symm),?_,d.trans t,j,k,?_,?_,?_,
    (balance_iff ..).mpr ⟨h,rfl,_,z,rfl⟩⟩
  · rw [x,h.debt,h.receipt,← paid _ h.performed]
    rfl
  · rw [x]; exact (paid_bounds _ h.performed).1
  · rw [x,h.debt]; exact n
  · rw [x,o]; exact h.performed.1.2.2.symm

theorem no_price (s : Service i.q) (u : verified i v c = some p) :
    (∃ k, p.acquired.object = .service k ∧ i.book.principal.object = .service k) ∧
    (∀ k, p.acquired.object ≠ .money k) ∧ p.acquired.conduct = .doAct ∧
    p.acquired.debtor = i.book.principal.debtor ∧ p.acquired.creditor = i.q.f.person := by
  have h := ground_accepted ((verified_iff ..).mp u).1
  obtain ⟨k,o⟩ := s
  rw [(identity u).2.1,h.debt,h.receipt]
  exact ⟨⟨k,o,o⟩,by change ∀ k, i.q.f.bond.object ≠ .money k; simp [o],
    h.performed.2.1.1.2.2.1.2.2.1,rfl,rfl⟩


theorem independent (i : Input) (c : Conditions) (own gift comp interest reason benefit) :
    let q := {i.q with f := {i.q.f with own, gift, otherCompensation := comp, independentInterest := interest}, reason, benefit}
    balanceAfter {i with q} = balanceAfter i ∧
    verified {i with q} .citation c = verified i .citation c := ⟨rfl,rfl⟩


theorem personal_separate (i : Input) (ss : List Foreign.Source) (c : Conditions) :
    let q := {i.q with f := {i.q.f with t := {i.q.f.t with selectPerson := ss}}}
    balanceAfter {i with q} = balanceAfter i ∧
    verified {i with q} .citation c = verified i .citation c := ⟨rfl,rfl⟩



theorem no_contract (h : Accepted i) (a : Attempt i.q) (d : Distinct i.book)
    (b : Benefit.Compatible i.q.benefit i.q.f) (c : Conditions) :
    author i = some (.intended,⟨.unreconciled,none⟩) ∧
    verified i .author c = none ∧
    Cession.Third.transfer i.q.f i.q.limits i.q.terms i.q.f.act.uid = none ∧
    (∀ p, verified i .citation c = some p ↔ LimitsMet i.q ∧ Allowed i.q c ∧
       Content i.q.f i.q.limits i.q.terms i.q.f.paid p) := by
  have k := (intended_iff i _).mpr ⟨h,d,b,a,rfl⟩
  refine ⟨k,?_,(a.refused i.book i.q.benefit).2.2,fun p => ?_⟩
  · simp [verified,claim,k]
  · rw [verified_iff,and_iff_right (show ground i .citation from h)]




def hearing (i : Input) (v : Voice) (c : Conditions) (box : Cession.Mail.Box)
    (r : Cession.Defence.Reading) (e : Plea) : Option (Portion × Bool) := do
  let share ← verified i v c
  if e.debt == some i.book.principal && e.demand == share.acquired &&
      Cession.Mail.sequenceOK box (event i.q).move i.q.cut
  then some (share,defence i.q share box r e)
  else none

theorem hearing_iff (i v c box r e p x) :
    hearing i v c box r e = some (p,x) ↔
    verified i v c = some p ∧ e.debt = some i.book.principal ∧ e.demand = p.acquired ∧
    Cession.Mail.ConsistentDates box (event i.q).move i.q.cut ∧
    (x = true ↔ Timely i.q p box r e) := by
  have eq : (x = true ↔ Timely i.q p box r e) ↔ defence i.q p box r e = x := by
    rw [← ThirdInKind.defence_iff]
    exact ⟨fun k => Bool.eq_iff_iff.mpr k.symm,fun k => by rw [k]⟩
  rw [eq]
  cases u : verified i v c with
  | none => simp [hearing,u]
  | some y =>
    by_cases yp : y = p
    · subst y
      simp [hearing,u,Cession.Mail.sequence_iff,and_assoc]
    simp [hearing,u,yp]




theorem held_iff (i v c box e p) :
    hearing i v c box .held e = some (p,true) ↔
    hearing i v c box .basis e = some (p,true) ∧
      ∀ d ∈ Cession.Defence.arrivals box [(event i.q).move] i.q.cut,
        e.plea.available.through d = true := by
  simp [hearing_iff,Timely,and_assoc]



theorem notice_cut {box r e} (u : hearing i v c box r e = some (p,true))
    {l d} (m : l ∈ box.letters) (h : Cession.Mail.Effective box.view
      (event i.q).move i.q.cut l) (a : l.reached = some d) :
    e.plea.arisen.through d = true ∧
    (r = .held → e.plea.available.through d = true) := by
  have k := ((hearing_iff ..).mp u).2.2.2.2.mp rfl
  have reached := (Cession.Defence.arrivals_iff box [(event i.q).move] i.q.cut d).mpr
    ⟨_,.head _,l,m,h,a⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,s,t⟩ := k
  exact ⟨s d reached,fun j => (t.resolve_left (by rw [j]; decide)) d reached⟩



theorem original_reports (b q) :
    balanceAfter (original b q) = (ThirdInKind.receive (outside b) q).map (·.after) ∧
    citation (original b q) = (ThirdInKind.receive (outside b) q).map (·.quotation) ∧
    author (original b q) = (ThirdInKind.run b q).map (fun z => (z.gift,z.explanation)) := by
  have a : accepted (original b q) = ThirdInKind.check (outside b) q := rfl
  have g : documented (original b q) = ThirdInKind.valid b q := rfl
  unfold balanceAfter citation author ThirdInKind.receive ThirdInKind.run
  rw [a,g]
  cases ThirdInKind.check (outside b) q <;> cases ThirdInKind.valid b q <;>
    exact ⟨rfl,rfl,rfl⟩

theorem original_verified (b q v c) :
    verified (original b q) v c = ThirdInKind.verified b q v c := by
  have t : claim (original b q) v = ThirdInKind.claim b q v := by
    obtain ⟨_,a,g⟩ := original_reports b q
    cases v with
    | citation => rw [claim,ThirdInKind.claim,a]; cases ThirdInKind.receive (outside b) q <;> rfl
    | author => rw [claim,ThirdInKind.claim,g]; cases ThirdInKind.run b q <;> rfl
  unfold verified ThirdInKind.verified
  rw [t]
  rfl

theorem original_hearing (b q v c box r e) :
    hearing (original b q) v c box r e = ThirdInKind.hearing b q v c box r e := by
  unfold hearing ThirdInKind.hearing
  rw [original_verified]
  rfl

end Dogma.ServiceViaLaw
