import Dogma.AmountTerms
import Dogma.OutsideRole



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
namespace Dogma.Amount.Bridge
open Life Life.Ledger Mixed Revision Components

def totals (b : Book) := (b.cash,b.offset,b.remaining,b.credited,b.excess)
def predict (i : Revision.Input) :=
  let h := (principalInput i.story).raw
  let t := h.terms
  let (a,b) := Compare.B.sums t (Life.visible h)
  (a,b,t.principal-(a+b),min t.principal (a+b),a+b-t.principal)

theorem aggregate (q : Integrated.Request) (p : Integrated.Policy) (z : Integrated.Report)
    (ok : Integrated.evaluate q p = .ok z) :
    totals z.answer.principal.book = predict q.input := by
  have h := (B.mixed (Revision.accepted
    (DerivedReturn.graph.mp (Integrated.graph.mp ok).1.ledger).run).1).1
  change totals z.ledger.primary.principal.book = _
  unfold totals
  rw [h.remaining,h.credited,h.excess,h.cash,h.offset]
  rfl

theorem total_compatible (q : Integrated.Request) (p : Integrated.Policy) (z : Integrated.Report)
    (ok : Integrated.evaluate q p = .ok z) (k : Order) (s : Parts)
    (units : s.total = q.input.story.raw.terms.principal) :
    (remains k s (z.answer.principal.book.cash+z.answer.principal.book.offset)).total =
      z.answer.principal.book.remaining := by
  have h := (B.mixed (Revision.accepted
    (DerivedReturn.graph.mp (Integrated.graph.mp ok).1.ledger).run).1).1
  rw [balance,units]
  exact h.remaining.symm

def encode (s : Parts) (_a : Option Agreement) (p : Nat) :=
  let h := Foundations.toLedger ⟨2,17,⟨1,2⟩,⟨2,1,2,p⟩⟩
  let i : Revision.Input :=
    ⟨⟨⟨⟨17,1,2,3,4,s.total,true⟩,1,[⟨1,17,1,1,.opened⟩,h]⟩,some 1,OutsideRole.rules⟩,{},{}⟩
  Integrated.Tests.recorded i

def readOld (s : Parts) (a : Option Agreement) (p : Nat) :=
  (Integrated.evaluate (encode s a p) Integrated.strict).map (fun z => totals z.answer.principal.book)

theorem page82 :
    readOld awarded.parts none 600 = .ok (600,0,400,600,0) ∧
    readOld awarded.parts (some first) 600 = .ok (600,0,400,600,0) ∧
    readOld ⟨0,0,500,0⟩ none 600 = .ok (600,0,0,500,100) ∧
    readOld ⟨0,0,1000,0⟩ none 600 = .ok (600,0,400,600,0) := by
  repeat' first | apply And.intro | rfl

theorem lost :
    ¬∃ f : Integrated.Request → Nat, ∀ a : Option Agreement,
      some (f (encode awarded.parts a 600)) = (m0942 a none).map Parts.capital := by
  rintro ⟨f,h⟩
  have x : f (encode awarded.parts none 600) = 400 := Option.some.inj (h none)
  have y : f (encode awarded.parts none 600) = 0 := Option.some.inj (h (some first))
  omega

theorem lost_composition :
    ¬∃ f : Integrated.Request → Nat, ∀ s : Parts,
      f (encode s none 600) = (remains {} s 600).capital := by
  rintro ⟨f,h⟩
  have x : f (encode awarded.parts none 600) = 400 := h awarded.parts
  have y : f (encode awarded.parts none 600) = 100 := h ⟨900,0,100,0⟩
  omega

end Dogma.Amount.Bridge
