import Dogma.PenaltyBefore
set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Advance
open Source (key Due)
open Pressure (Message Response Situation offer asProposed assent Accepted)
def certificate (p : Page) (s : Situation) (m : Item Message)
    (r : Item Response) (f : Writing.Form) : Founding :=
  let o := printed p (offer s m (some r) f)
  .consent ⟨m.what.fromParty,m.time,o,if asProposed s m then .yes else .no⟩
    ⟨r.what.byWhom,r.time,o,if assent s m (some r) then .yes else .no⟩




def negotiated (v : View) (p : Page) (s : Situation) (m : Item Message)
    (r : Item Response) (f : Writing.Form) :=
  if s.b==key p && s.cut==p.asOf then select v p (certificate p s m r f)
  else none
theorem prior_iff (p s m r f) (k : s.b=key p) :
    established p (certificate p s m r f) ↔
      p.papers.draft=some (offer s m (some r) f) ∧ asProposed s m=true ∧
      Accepted s m (some r) ∧ r.time.earlier (event p)=true := by
  have same (a b : Writing.Offer) : printed p a=printed p b ↔ a=b :=
    ⟨fun u => congrArg Edition.content u,fun u => congrArg (printed p) u⟩
  simp only [certificate,established,same,and_self]
  have visible (v : Bool) : (if v then Evidence.yes else .no)=.yes ↔ v=true := by
    cases v <;> simp
  simp only [visible,Pressure.assent_iff]
  constructor
  · rintro ⟨⟨a,g,l⟩,u,z,_,_,_,d⟩
    exact ⟨l.symm ▸ g,u,z,d⟩
  · rintro ⟨g,u,z,d⟩
    obtain ⟨_,_,i,_,_⟩ := (Pressure.proposal_iff ..).mp u
    have z' := z
    obtain ⟨w,eq,_,_,_,_,j,_,e,_⟩ := z'
    cases eq
    have h : m.time.earlier (event p)=true := by
      simp only [Moment.before_iff] at d e ⊢
      omega
    exact ⟨⟨_,g,rfl⟩,u,z,k ▸ i,k ▸ j,h,d⟩
theorem negotiated_iff (v p s m r f z) : negotiated v p s m r f=some z ↔
    s.b=key p ∧ s.cut=p.asOf ∧
    p.papers.draft=some (offer s m (some r) f) ∧
    asProposed s m=true ∧ Accepted s m (some r) ∧
    r.time.earlier (event p)=true ∧
    (v=.madeBefore ∨ p.papers.active.earlier (event p)=true) ∧
    Due p .agreement z := by
  unfold negotiated
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq] at h
  · rw [choice,prior_iff _ _ _ _ _ h.1]
    simp only [h.1,h.2,true_and,and_assoc,basis,certificate]
  · exact ⟨(fun q => by cases q), fun q => False.elim (h ⟨q.1,q.2.1⟩)⟩
theorem statutory (v p d t z) : select v p (.statute d t)=some z ↔
    (∃ a, p.papers.law=some a ∧ d=printed p a) ∧ t.earlier (event p)=true ∧
    (v=.madeBefore ∨ p.papers.active.earlier (event p)=true) ∧ Due p .law z := by
  simp only [choice,basis,established,and_assoc]
end Dogma.Forfeit.Law.File.Advance
