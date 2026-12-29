import Dogma.AccidentalReview
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Gain.Accident
open One.GainReturn.Movement



def resume (f : File) (x : Return) : Option Decision :=
  match f.episode with
  | .mixed _ => none
  | .paidBy u => (title f).map fun _ => investigate u.posting f.debts x

theorem bankTitle (f : File) (u b) (e : f.episode=.paidBy u) :
    title f=some b ↔ Acted u f.cut ∧ Clear (paid u) f ∧
      b=returned u.posting (decrease u.posting) := by
  rw [title_iff,Owed,e]
  constructor
  · rintro ⟨z,⟨a,rfl⟩,c,rfl⟩
    exact ⟨a,c,rfl⟩
  · rintro ⟨a,c,rfl⟩
    exact ⟨_,⟨a,rfl⟩,c,rfl⟩

theorem continue_iff (f : File) (u x b a v) (e : f.episode=.paidBy u) :
    resume f x=some (.reply (.examined b a v)) ↔
    title f=some b ∧ assessed u.posting (some 0) x=some (.examined b a v) := by
  simp only [resume,e,Option.map_eq_some']
  constructor
  · rintro ⟨c,k,q⟩
    obtain ⟨_,_,d⟩ := (bankTitle f u c e).mp k
    obtain ⟨_,_,p,_⟩ := receipt _ _ _ _ _ _ q
    exact ⟨k.trans (congrArg some (d.trans p.symm)),((diagnosis ..).mp q).2⟩
  · rintro ⟨w,g⟩
    have k := ((bankTitle f u b e).mp w).2.1.2.1
    exact ⟨b,w,(diagnosis ..).mpr ⟨(sameBook ..).mp k,g⟩⟩

theorem later (f x b a v) (h : resume f x=some (.reply (.examined b a v))) :
    title f=some b ∧ ∃ u, f.episode=.paidBy u ∧ b.units=u.proposal.what.amount ∧
      (∃ n, Received b x.offer.time x.accepted n ∧ a.credited+a.extra=n) ∧
      a.credited+a.openAmount=decrease u.posting ∧
      a.credited+a.openAmount=increase u.posting := by
  cases e : f.episode with
  | mixed => simp [resume,e] at h
  | paidBy u =>
    obtain ⟨w,g⟩ := (continue_iff f u x b a v e).mp h
    obtain ⟨i,k,rfl⟩ := (bankTitle f u b e).mp w
    have r := (diagnosis u.posting f.debts x _ a v).mpr ⟨(sameBook ..).mp k.2.1,g⟩
    obtain ⟨_,_,_,n,d,p,m,o⟩ := receipt _ _ _ _ _ _ r
    exact ⟨w,u,rfl,(supportedByWire _ _ _ i k.2.1).2.1,⟨n,d,p⟩,m,o⟩

def exampleOf : Episode → Author.Example
  | .paidBy _ => .paymentWithoutDebt
  | .mixed m => .mixture m.contact.what.stock.material

theorem attribution (f b) (h : title f=some b) :
    Author.basis (exampleOf f.episode)=b.basis ∧
    Origin.catalog .explanation ⟨true,.unsupportedGain,.none⟩=some b.basis ∧
    (∀ m, f.episode=.mixed m →
      ∃ s, Author.consistent m.contact.what.stock.material m.start.what.amount
        m.finish.what.amount s b.units ∧ Linked m f.cut ∧ b=claim (distribute m s b.units)) := by
  obtain ⟨z,k,_,rfl⟩ := (title_iff ..).mp h
  refine ⟨?_,rfl,?_⟩
  · cases f.episode <;> rfl
  intro m e
  rw [e] at k
  obtain ⟨r,s,n,a,rfl⟩ := k
  exact ⟨s,a,r,rfl⟩

end Dogma.Gain.Accident
