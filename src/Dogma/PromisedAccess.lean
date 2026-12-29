import Dogma.PromiseScope
import Dogma.SuretyRoute
import Dogma.MeansCourse
import Dogma.MeansDocket
import Dogma.ReplyExamples
set_option autoImplicit false
namespace Dogma.Personal.Routes
open Promise Secondary Secondary.Means




def relationship (c : Cover) (x : DebtBalance) (src : Source) (u : Suit) : Relation :=
  ⟨x.file.debt,u.p,u.qty,c.signed,if src=.statute then .statute else .security true,true⟩

def ordinaryDebt (src : Source) (c : Cover) (x : DebtBalance) (due : Moment) :=
  decide (src ≠ .regular ∧ c.guaranty.route=.subsidiary ∧ x.component=.principal ∧
      x.file.debt.object=.money x.currency ∧ x.due=x.file.debt.units ∧ x.file.defaultAt=some due)

def filed (src : Source) (v : Reading) (c : Cover) (x : DebtBalance) (due cut : Moment)
    (h : History) (s : Option Snapshot) :=
  if ordinaryDebt src c x due then
    (recover c x cut).bind fun u => assess v (relationship c x src u) due cut (Instant.visibleHistory h cut) s
  else none

theorem filed_iff (src v c x due cut h s z) : filed src v c x due cut h s=some z ↔
    src ≠ .regular ∧ c.guaranty.route=.subsidiary ∧ x.component=.principal ∧
    x.file.debt.object=.money x.currency ∧ x.due=x.file.debt.units ∧
    x.file.defaultAt=some due ∧
    ∃ u, recover c x cut=some u ∧ Established .citation (relationship c x src u) cut ∧
      addressed (relationship c x src u) due cut h.request=true ∧
      (∀ e, (Instant.visibleHistory h cut).answer=some e → valid h.request e=true) ∧
      review v h.request.uid x.due 0 (schedule .receipt (Instant.visibleHistory h cut) cut) u.qty cut s=some z := by
  by_cases ok : ordinaryDebt src c x due=true
  · rw [filed,if_pos ok]
    rw [ordinaryDebt,decide_eq_true_eq] at ok
    rw [Option.bind_eq_some]
    simp only [assess_iff,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2,true_and,ne_eq,not_false_eq_true]
    exact Iff.rfl
  · rw [filed,if_neg ok]
    rw [ordinaryDebt,decide_eq_true_eq] at ok
    exact iff_of_false (by intro e;cases e)
      (fun a => ok ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1⟩)

def answerStep (h : History) (cut : Moment) : Obligations.Surety.Reply :=
  if silent .receipt h.request h.answer cut then .reasonableTimeExpired
  else if denied h.answer cut=0 then .pending else .refused

theorem bridge (src v c x due cut h s z)
    (ok : filed src v c x due cut h (some s)=some z) :
    ∃ u, recover c x cut=some u ∧ z.eligible=schedule .receipt (Instant.visibleHistory h cut) cut ∧
      z.maySeek=seek src (answerStep (Instant.visibleHistory h cut) cut) (.together v) (union s.amounts) z.eligible u.qty ∧
      z.maySeek ≤ z.eligible ∧ z.maySeek ≤ u.qty := by
  obtain ⟨ns,_,_,_,_,_,u,had,_,_,_,k⟩ := (filed_iff ..).mp ok
  obtain ⟨b,e,_,_,_,_,_,_,el,_,take⟩ := (review_iff ..).mp k
  cases e
  refine ⟨u,had,el,?_,?_,?_⟩
  · rw [el,take]
    have step (r : Obligations.Surety.Reply) (d : Nat) (m : met src r=true) :
        seek src r (.together v) (union s.amounts) d u.qty =
          min u.qty (access v d (union s.amounts)) := by
      cases src <;> simp_all only [seek,m,if_true,ne_eq,not_true_eq_false]
    unfold answerStep
    split
    · exact (step _ _ ((order ..).mpr (.inr (.inr rfl)))).symm
    · rename_i nsil
      split
      · rename_i e
        simp [schedule,nsil,e,seek,order,ns]
        cases v <;> simp [access]
      · exact (step _ _ ((order ..).mpr (.inr (.inl rfl)))).symm
  · rw [el,take]
    cases v <;> simp only [access] <;> (try split) <;> omega
  · rw [take];exact Nat.min_le_left _ _

theorem notSent (src v c x due cut request s) (r : Answer)
    (later : r.time.through cut = false) :
    filed src v c x due cut ⟨request,some r⟩ s = filed src v c x due cut ⟨request,none⟩ s := by
  simp [filed,Instant.visibleHistory,Option.filter,later]

theorem notReceived (src v c x due cut request s) (r : Answer) (t : Moment)
    (later : t.through cut = false) :
    filed src v c x due cut ⟨request,some {r with what:={r.what with received:=some t}}⟩ s =
    filed src v c x due cut ⟨request,some {r with what:={r.what with received:=none}}⟩ s := by
  cases g : r.time.through cut <;> simp [filed,Instant.visibleHistory,Option.filter,later,g]

namespace Parts
open Secondary.Trials
def deal : Cover := ⟨{bank with debtor:=2,surety:=3,route:=.subsidiary,scope:=.specified 7},
  .document 17,[debt 100],[17],⟨0,1⟩,0⟩
def accrued : DebtBalance := ⟨⟨debt 100,⟨0,0⟩,some due⟩,debt 100,1,100,.principal⟩
def askFor (n : Nat) (r : Option Answer) (v := Reading.uncovered) (k := 3) :=
  (filed .pact v deal accrued due cut ⟨call,r⟩ (some ⟨k,cut,100,⟨n,0,0⟩⟩)).map
    (fun z => (z.eligible,z.maySeek))
def part := some (reply 30 (some last))
theorem changes :
    askFor 0 part=some (30,30) ∧ askFor 10 part=some (30,20) ∧
    askFor 10 part .exhaust=some (30,0) ∧ askFor 10 part .complete=some (30,30) ∧
    askFor 0 (some (reply 0 (some last)))=some (0,0) ∧
    askFor 0 none=some (100,100) ∧ askFor 10 part .uncovered 4=none := by
  repeat' first | apply And.intro | rfl
def checked (src : Source) (i : Instrument) (x := accrued) :=
  (filed src .uncovered {deal with guaranty:=i} x due cut
    ⟨call,part⟩ (some ⟨3,cut,100,⟨10,0,0⟩⟩)).map fun z => z.maySeek

theorem permission :
    checked .pact deal.guaranty=some 20 ∧ checked .statute deal.guaranty=some 20 ∧
    checked .regular deal.guaranty=none ∧
    checked .pact {deal.guaranty with route:=.solidary}=none ∧
    checked .statute {deal.guaranty with route:=.solidary}=none ∧
    checked .pact {deal.guaranty with route:=.agreedOrder}=none ∧
    checked .pact {deal.guaranty with covers:=fun _ => false}=none ∧
    checked .statute {deal.guaranty with activeOn:=fun _ => false}=none ∧
    checked .pact deal.guaranty {accrued with component:=.interest}=none := by
  repeat' first | apply And.intro | rfl

def atLater (e : Option Answer) (t : Moment) :=
  (filed .pact .uncovered deal accrued due t ⟨call,e⟩ (some ⟨3,t,100,⟨0,0,0⟩⟩)).map
    fun z => (z.eligible,z.maySeek)

theorem late :
    askFor 0 (some (reply 101 (some ⟨7,2⟩) 7)) = some (100,100) ∧
    askFor 0 (some (reply 100 (some ⟨7,2⟩) 7)) = some (100,100) ∧
    atLater (some (reply 101 (some ⟨7,2⟩) 7)) ⟨7,0⟩ = some (100,100) ∧
    atLater (some (reply 101 (some ⟨7,2⟩) 7)) ⟨7,1⟩ = none ∧
    atLater (some (reply 100 (some ⟨7,2⟩) 7)) ⟨7,1⟩ = some (100,100) ∧
    atLater (some (reply 30 (some last))) last = some (0,0) ∧
    atLater (some (reply 30 (some last))) ⟨5,10⟩ = some (30,30) ∧
    atLater none last = some (0,0) ∧ atLater none ⟨5,10⟩ = some (100,100) := by
  repeat' first | apply And.intro | rfl

end Parts
end Dogma.Personal.Routes
