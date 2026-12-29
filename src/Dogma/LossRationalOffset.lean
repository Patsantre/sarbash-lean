import Dogma.LossRationalNet
import Dogma.OffsetExpense


set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Plural.Against.Timeline.Later
open ShareBack Fraction.Insolvent.Rational

def after (q : Inquiry) (own : Evidence) (d : End) (s : Moment) (p : Person) :=
  (equivalent q own .ordinary).bind fun f => check (matter f d) q.t s p

theorem compared (q own d s p l) : after q own d s p=some l ↔
    ∃ z k,run q=some z ∧ 0<z.extinguished ∧ q.a.said.what.received=some k ∧
    check (matter ⟨q.a.loan,q.a.via,k,comparison q k z.extinguished,own,.ordinary⟩ d)
      q.t s p=some l := by
  simp only [after,Option.bind_eq_some,representation]
  exact ⟨fun ⟨_,⟨z,k,g,w,y,e⟩,h⟩ => ⟨z,k,g,w,y,e ▸ h⟩,
    fun ⟨z,k,g,w,y,h⟩ => ⟨_,⟨z,k,g,w,y,rfl⟩,h⟩⟩

theorem lossFromFacts {q own d s p l} (h : after q own d s p=some l) :
    own=.yes ∧ d.fullLedger=.yes ∧ (applied q).book.due=0 ∧
    byPerson q.a.via (applied q).book.credits=q.a.loan.file.face ∧
    p≠q.a.via ∧ p≠d.openFor ∧ l.whole.count+1=q.a.loan.file.group.payers.ids.length ∧
    ∃ z k,run q=some z ∧ 0<z.extinguished ∧ q.a.said.what.received=some k ∧
      let f : Fraction.Entry := ⟨q.a.loan,q.a.via,k,comparison q k z.extinguished,own,.ordinary⟩
      l.whole.total+Fraction.Insolvent.receivedBack f q.t d.openFor=q.a.loan.file.face ∧
      l.parts.credited+(remains l).total=l.whole.total ∧
      l.parts.credited+l.parts.extra=Fraction.Insolvent.receivedBack f q.t p*l.whole.count := by
  obtain ⟨f,same,h1⟩ := Option.bind_eq_some.mp h
  obtain ⟨g,_,n,y,_,w,m,_⟩ := receipt h1
  obtain ⟨_,_,⟨u,known⟩,_⟩ := g.1
  obtain ⟨z,k,r,e,t,rfl⟩ := (representation ..).mp same
  have ap := wholeExpense (q:=q) (own:=own) (c:=d.fullLedger) (u:=.ordinary)
    (xs:=[]) (z:=u) (Option.bind_eq_some.mpr ⟨_,same,known⟩)
  exact ⟨ap.1,ap.2.1,ap.2.2.1,ap.2.2.2.1,g.2.2.1,g.2.2.2.2,n,z,k,r,e,t,y,w,m⟩

theorem preserves {q own d s p l} (h : collect q own d s p=some l) :
    ∃ b,after q own d s p=some b ∧ b.whole=l.whole ∧
      remains b=Fraction.Insolvent.openPart l ∧
      b.gone.total=l.gone.extinguished*b.gone.count := by
  obtain ⟨f,k,h⟩ := Option.bind_eq_some.mp h
  have a := same h
  exact ⟨_,Option.bind_eq_some.mpr ⟨_,k,a.1⟩,rfl,rfl,a.2⟩

end Dogma.Plural.Against.Timeline.Later
