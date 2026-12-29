import Dogma.RightHolder
import Dogma.CessionConsent
set_option autoImplicit false
namespace Dogma.Cession.Holder.Document



def paper (m : Move) (c : Bargain) : Event := ⟨m,.agreement c,some m.date⟩
def review (xs : List Bond) (r : Right) (m : Move) (c : Bargain) (t : Moment)
    (f : Votes.Facts) (x : Exchange) :=
  if Votes.lawfulSubject r m c.quantity f && Votes.features r m c.quantity f &&
    x.title.basis == .agreement && x.price.basis == .agreement then
    sale xs r (paper m c) t true x
  else none

theorem certified (xs r m c t f x z ys) :
    review xs r m c t f x = some (z,ys) ↔
      Votes.title r m t c f .prevent = .shifted z ∧ c.quantity = r.b.units ∧
      x.title.basis = .agreement ∧ x.price.basis = .agreement ∧
      describes r m x = true ∧ portfolio xs r.b .creditor m.next = some ys := by
  have part (b : Bool) (u : Option (Share × List Bond)) :
      (if b then u else none) = some (z,ys) ↔ b = true ∧ u = some (z,ys) := by
    cases b <;> simp
  simp [review,part,sold,Votes.title_iff,Votes.features_iff,paper]
  simp [and_assoc,and_left_comm,and_comm]

theorem demands (xs r m c t f x z ys)
    (h : review xs r m c t f x = some (z,ys)) :
    x.title.answer.byWhom = m.next ∧ x.title.answer.against = r.b.answer.byWhom ∧
    x.title.answer.object = .right r.b.key ∧ x.title.deal ≠ r.b.deal ∧
    x.price.answer.byWhom = r.b.answer.byWhom ∧ x.price.answer.against = m.next ∧
    z.acquired.b.answer = {r.b.answer with byWhom:=m.next} ∧ z.acquired.b ∈ ys := by
  unfold review at h
  split at h
  · obtain ⟨a,b,d,e,g,i,k,k2,j,w⟩ := twoRelations _ _ _ _ _ _ _ _ h
    refine ⟨e,d,a,b,g,i,?_,k⟩
    obtain ⟨_,_,_,_,u,v,l⟩ := k2
    simp [Bond.answer,w,j,u,v,l,paper]
  · contradiction

open Test
def book (n value : Nat) (f : Votes.Facts := {}) (assent := true) :=
  review xs lot.acquired (action lot.acquired n).move ⟨6,8,true,assent,n⟩
    ⟨6,2⟩ f (bargain lot.acquired value)
theorem market :
    (book 60 42).map (·.2) = some second ∧ (book 60 70).map (·.2) = some second ∧
    book 61 42 = none ∧ book 60 0 = none ∧ book 60 42 {} false = none ∧
    book 60 42 {ban:=true} = none ∧ book 60 42 {essential:=true} = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Holder.Document
