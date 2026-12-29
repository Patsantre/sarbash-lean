import Dogma.ImmediateWorld
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

theorem atOneDate (i x s r u o) (ok : combine i x s r=.ok (u,o)) :
    i.input.story.raw.asOf=s.asOf.day ∧
    (∀ e ∈ i.input.story.raw.events, Separate s (atEvent e)) ∧
    (∀ d ∈ i.documents, Separate s (stampOf d)) ∧
    (∀ p ∈ i.payouts, Separate s (atEvent p.event)) := by
  obtain ⟨f,_,a,b,c,_⟩ := ((together_iff ..).mp ok).1
  exact ⟨f,fun _ h => (a _ h).1,b,c⟩

theorem crossing (i x s r)
    (h : (∃ d ∈ i.documents, (stampOf d).through s.asOf=false) ∨
         (∃ p ∈ i.payouts, (atEvent p.event).through s.asOf=false) ∨
         (∃ e ∈ i.input.story.raw.events, ∃ m ∈ s.mail, recorded s.asOf m=true ∧
           ∃ v a, act s.asOf m v=some a ∧ a.time=atEvent e)) :
    combine i x s r=.error .notCurrent := by
  have no : ¬OneCut i s := by
    rintro ⟨_,_,raw,docs,pays,_⟩
    rcases h with ⟨d,p,a⟩|⟨d,p,a⟩|⟨e,p,m,f,b,v,c,k,t⟩
    · exact Bool.false_ne_true (a.symm.trans (docs _ p).1)
    · exact Bool.false_ne_true (a.symm.trans (pays _ p).1)
    · exact (raw _ p).1.2 _ f b v c k t
  simp [combine,simultaneous_iff,no]



def SameRecord (b e : Packet) (v : Trigger) :=
  b.asOf.through e.asOf=true ∧ b.mail=e.mail ∧
  ((b.scope v).expired=.yes → (e.scope v).expired=.yes) ∧
  ((b.scope v).expired=.yes → (b.scope v).exhaustive=.yes →
   ∀ m ∈ e.mail, recorded e.asOf m=true → ∀ a, act e.asOf m v=some a →
     a.prompt=.yes → recorded b.asOf m=true ∧ act b.asOf m v=some a)

theorem cannotTurn (b e v) (ok : SameRecord b e v) (miss : b.outcome v=.missed) :
    e.outcome v≠.performed := by
  obtain ⟨expired,complete,all⟩ := (failure ..).mp miss
  intro yes
  obtain ⟨m,h,r,a,g,f⟩ := (fulfilled ..).mp yes
  obtain ⟨k,u⟩ := ok.2.2.2 expired complete _ h r _ g f
  have no := all m (ok.2.1.symm ▸ h) k
  have late := (found ..).mpr ⟨a,u,f⟩
  rw [no] at late
  contradiction

end Dogma.Repeat.Immediate
