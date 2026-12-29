import Dogma.VoluntaryDelivery



set_option autoImplicit false
namespace Dogma.Plural.Active.FreePayment

theorem written (v u p a r t stakes xs priority) (v' : Method) (ys : Table) :
    settlement v u p a r t stakes (.written xs) priority =
    settlement v' u p a r t ys (.written xs) priority := by
  simp [settlement,distribute,directed,source]

theorem exactRows (v u p a ls i t stakes agreed priority ys)
    (ok : Opened a) (quiet : Silent a ls t) (member : p ∈ a.debt.file.group.holders.ids) :
    settlement v u p a (event a ls i t p) t stakes (.written agreed) priority = some ys ↔
      wholeThing a.debt = false ∧ (∃ k, a.debt.file.object = .money k) ∧
      ∃ rows, Named.Same a.debt.file.group.holders.ids agreed rows ∧
        Division a.debt.file .holders rows ∧ ShareBack.others p rows = ys := by
  have got := (reaches u priority a ls i t p quiet).mpr ⟨ok,member⟩
  rw [settlement_iff]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨_,_,paid⟩
    obtain ⟨_,c,rows,d,⟨div,which⟩,others⟩ := (distribute_iff ..).mp paid
    cases c with
    | none => simp [directed,source,Option.bind,bind] at d
    | some q =>
      obtain ⟨x,same,named⟩ := (directed_iff ..).mp d
      have eq : agreed=x := by simpa [source] using same
      obtain rfl := eq
      rcases which with e|⟨bad,_⟩
      · cases e
        exact ⟨_,named,div,others⟩
      · contradiction
  · rintro ⟨rows,named,div,others⟩
    exact ⟨_,got,(distribute_iff ..).mpr ⟨⟨member,rfl,by simp [ShareBack.byPerson]⟩,
      some rows,rows,(directed_iff ..).mpr ⟨agreed,rfl,named⟩,⟨div,Or.inl rfl⟩,others⟩⟩

open Trials

def bookAgreement (last : Nat) : Table := [(22,last),(20,50),(21,120)]
def account (p : Person) (n := 130) :=
  settlement .agreedOnly .fixed p (banks 300) (event (banks 300) [] 1 (day 10) p)
    (day 10) holdings (.written (bookAgreement n))

theorem threeBanks :
    holdings = [(20,300*30/100),(21,300*50/100),(22,300*20/100)] ∧
    account 20 = some [(21,120),(22,130)] ∧
    account 21 = some [(20,50),(22,130)] ∧
    account 22 = some [(20,50),(21,120)] ∧
    account 22 131 = none ∧ account 23 = none ∧
    settlement .stakes .fixed 20 (banks 300) (event (banks 300) [] 1 (day 10) 20)
      (day 10) [(20,10),(21,150),(22,140)] (.written (bookAgreement 130)) = account 20 := by
  decide
end Dogma.Plural.Active.FreePayment
