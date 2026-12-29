import Dogma.IndemnityTests
set_option autoImplicit false
namespace Dogma.Indemnify.Title

theorem sameAccount (f p w es z) (h : review f p w es=some z) :
    sameCase f=true ∧ f.original.b.source=f.damage.event ∧ f.damage.event=f.cause.key ∧ f.sameLoss=true := by
  obtain ⟨a,b,_⟩ := (accounted ..).mp h
  have m : sameCase f=true := by cases k : sameCase f <;> simp_all [gross]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,src,ev,_⟩ := (identity ..).mp m
  simp only [evidence,Bool.and_eq_true,and_assoc] at b
  exact ⟨m,src.trans ev.symm,ev,b.1⟩



theorem afterLast (f n s e) (ok : sameCase f=true) (w : f.wrongful=true)
    (l : f.sameLoss=true) (routeOk : addressee f n e=.coverage)
    (earlier : s.covered≠n)
    (paidAll : s.covered+credit n s e=n) :
    moved f .afterFull n s e=s.retained := by
  by_cases h : 0<s.retained
  · obtain ⟨a,b⟩ := (route ..).mp routeOk
    have pos : 0<credit n s e := by omega
    exact (amount _ _ _ _ _ _ h).mpr ⟨ok,w,l,b,a,by simp [request,pos,paidAll]⟩
  · have b := bound f .afterFull n s e
    omega

theorem passedAll (f n) (es : List (Item Delivery)) (s : State)
    (ok : sameCase f=true) (w : f.wrongful=true) (l : f.sameLoss=true)
    (prior : s.covered=n → s.retained=0) :
    let z := es.foldl (step f .afterFull n) s
    z.covered=n → z.retained=0 := by
  induction es generalizing s with
  | nil => exact prior
  | cons e _es ih =>
    apply ih
    cases k : addressee f n e with
    | coverage =>
      simp only [step,k,book]
      intro complete
      by_cases h : s.covered=n
      · simp [prior h]
      · rw [afterLast _ _ _ _ ok w l k h complete,Nat.sub_self]
    | original => simp only [step,k,book];intro g;simp [prior g]
    | successor => exact (by simpa [step,k,book] using prior)
    | unrelated => exact (by simpa [step,k,book] using prior)

theorem fulfilled (f w es z) (h : review f .afterFull w es=some z)
    (wrong : f.wrongful=true) (loss : 0<f.damage.gross) (claim : 0<f.original.b.units) :
    (0<z.acquired ↔ z.covered=f.damage.gross) ∧
    (z.covered=f.damage.gross → z.acquired=f.original.b.units ∧ z.retained=0 ∧ z.toVictim=0) := by
  obtain ⟨ok,_,_,l⟩ := sameAccount _ _ _ _ _ h
  have c := conservation _ _ _ _ _ h
  have k : z.covered=f.damage.gross → z.retained=0 := by
    obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
    exact passedAll _ _ _ _ ok wrong l (by simp only [start]; omega)
  have necessary := onlyAfterFull _ _ _ _ h
  simp only [State.acquired] at *
  omega

namespace Trials
def wrongEvent := {x with damage:={x.damage with event:=88}}
def entire (n : Nat) (p := Extent.afterFull) :=
  view (file 100 n) p [fund 10 1 100] 16 9
theorem returned :
    assign wrongEvent .proportional 100 (start wrongEvent) payment=none ∧
    inspect wrongEvent [payment]=none ∧
    assign {x with damage:={x.damage with bearer:=3}} .whole 100 (start x) payment=none ∧
    assign {x with damage:={x.damage with currency:=3}} .whole 100 (start x) payment=none ∧
    entire 99=some ⟨0,99,0,0,100,0⟩ ∧
    entire 100=some ⟨0,100,0,0,100,0⟩ ∧
    entire 101=some ⟨0,101,0,0,100,0⟩ ∧
    entire 101 .proportional=some ⟨1,100,0,0,100,0⟩ ∧
    final .afterFull [payment,fund 10 2 60,fund 10 3 100]=some ⟨0,100,0,0,100,100⟩ := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify.Title
