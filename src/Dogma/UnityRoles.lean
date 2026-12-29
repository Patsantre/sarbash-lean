import Dogma.UnityTrials
set_option autoImplicit false
namespace Dogma.Unity



structure Instruction where
  title : Bond
  recipient : Person
  deriving Repr, DecidableEq

def otherPerson (v : Instruction) (x : Demand) :=
  v.title.matches x && x.byWhom != x.against

theorem two (v x) :
    otherPerson v x = true ↔
    Owes v.title x.against x.byWhom x.conduct x.object x.quantity ∧ x.byWhom≠x.against := by
  simp only [otherPerson,Bool.and_eq_true,demand_iff,bne_iff_ne]

theorem required (v l n) :
    rule v.title l n=.separate ↔ ∃ x, otherPerson v x=true := by
  rw [separate]
  constructor
  · intro h
    exact ⟨v.title.answer,(two ..).mpr ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,h.symm⟩⟩
  · rintro ⟨x,k⟩
    obtain ⟨⟨d,c,_⟩,ne⟩ := (two ..).mp k
    rw [d,c];exact ne.symm

theorem different (v : Instruction) (p l n) :
    (∃ x,otherPerson {v with recipient:=p} x=true) ↔ rule v.title l n=.separate :=
  (required v l n).symm

theorem address :
    let u := Trials.student.b
    otherPerson ⟨u,2⟩ u.answer=true ∧ rule u false false=.separate ∧
    otherPerson ⟨u,6⟩ {u.answer with byWhom:=6}=false ∧
    rule {u with creditor:=2} false false=.gone ∧
    rule {u with creditor:=2} true false=.retained ∧
    otherPerson ⟨{u with creditor:=2},6⟩ {u.answer with byWhom:=2}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Unity
