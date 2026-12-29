import Dogma.Takeover


set_option autoImplicit false
namespace Dogma.Assumption.Takeover

inductive Timing where | same | later deriving DecidableEq, Repr
structure Case where
  text : Text
  signed : List Signature
  scope : Scope
  timing : Timing

def beginsBy (u : Timing) (d k : Moment) := d.through k && (u==Timing.same || d.earlier k)
def start (x : Case) (k : Moment) :=
  if x.text.clause==.subsidiary then
    (effective x.scope x.text x.signed k).filter fun d => beginsBy x.timing d k
  else none
def Opened (x : Case) (k d : Moment) :=
  x.text.clause=.subsidiary ∧ Made x.scope x.text x.signed k d ∧
    (x.timing=.same ∨ d.earlier k=true)

theorem started (x k d) : start x k=some d ↔ Opened x k d := by
  unfold start
  cases h : effective x.scope x.text x.signed k <;>
    by_cases w : x.text.clause=.subsidiary <;> simp [Opened,←made,Option.filter,h,w,beginsBy]
  have y := ((made ..).mp h).2.1
  simp [y]
  exact ⟨fun ⟨p,rfl⟩ => ⟨rfl,p⟩,fun ⟨rfl,p⟩ => ⟨p,rfl⟩⟩

def switched (x : Case) (d : Moment) :=
  Later.changed x.text.subject x.text.ref.incoming d

theorem follows (x k d) (h : start x k=some d) :
    (switched x d).additional=x.text.ref.original ∧
    (switched x d).debt.debtor=x.text.ref.incoming ∧
    (switched x d).debt.creditor=x.text.ref.creditor ∧ d.through k=true ∧
    (d=k → x.timing=.same) ∧ (∀ i,x.text.delay=some i → i.through k=true) ∧
    ∀ p,p=x.text.ref.creditor ∨ p=x.text.ref.incoming →
      ∃ z ∈ x.signed,z.text=x.text ∧ z.time.through k=true ∧ z.who=p := by
  obtain ⟨_,m,q⟩ := (started ..).mp h
  obtain ⟨_,_,_,a,e,_⟩ := partiesAt _ _ _ _ _ m
  have y := m.2.1
  refine ⟨m.1.2.2.2.1,rfl,m.1.2.2.1,y,?_,?_,?_⟩
  · rintro rfl
    simp [Moment.before_iff] at q
    exact q
  · intro i u
    have r := e i u
    simp only [Moment.through_iff] at r y ⊢
    omega
  intro p f
  obtain ⟨z,l,t,w,r⟩ := a p f
  simp only [Moment.through_iff] at y w
  exact ⟨z,l,t,by simp only [Moment.through_iff];omega,r⟩

theorem after (x k d) (h : start x k=some d) :
    Word.choose .context ⟨true,false,false⟩ .unresolved=some [.secondary] ∧
    Word.choose .inclusive ⟨true,false,false⟩ .unresolved=some [] ∧
    x.text.clause=.subsidiary ∧
    Secondary.Established .citation (switched x d) k := by
  obtain ⟨cl,m,_⟩ := (started ..).mp h
  obtain ⟨s,c,_⟩ := m.2.2.2
  obtain ⟨⟨p,u,z⟩,_,_⟩ := c.2.2
  refine ⟨rfl,rfl,cl,?_⟩
  have t := m.2.1
  have n := m.1.2.2.2.2.2
  have f := m.1.2.2.1
  have o := m.1.2.2.2.1
  simp [Secondary.Established,Secondary.named,switched,Later.changed,Cession.replace,t,o,f,n]
  simp only [pact] at p u z
  exact ⟨Ne.symm z,u,p⟩
end Dogma.Assumption.Takeover
