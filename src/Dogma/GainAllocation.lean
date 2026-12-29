import Dogma.GainVoice
set_option autoImplicit false
namespace Dogma.Gain.Author

theorem whole (e : Item Transfer) (b : Bond) :
    recover e=some b ∧ b.units=e.what.delivered ↔
    e.what.sender≠e.what.recipient ∧ e.what.onSenderAccount=true ∧
    0<e.what.delivered ∧ e.what.supported=0 ∧
    b=⟨e.uid,e.deal,e.uid,.enrichment,e.what.recipient,e.what.sender,
       .doAct,.money e.what.currency,e.what.delivered⟩ := by
  rw [recover_iff]
  constructor
  · rintro ⟨⟨ne,q,n,p,g,rfl⟩,eq⟩
    change n=e.what.delivered at eq
    exact ⟨ne,q,by omega,by omega,by rw [eq]⟩
  rintro ⟨ne,q,p,h,rfl⟩
  exact ⟨⟨ne,q,_,p,by simp [h],rfl⟩,rfl⟩

theorem change (k a b) :
    (∃ s n, consistent k a b s n) ↔ Conserves a b ∧ a≠b := by
  constructor
  · rintro ⟨s,n,p⟩
    refine ⟨p.2.1,?_⟩
    intro e; subst b
    obtain ⟨g,⟨_,h,_⟩|⟨_,h,_⟩⟩ := (movement ..).mp p <;> omega
  rintro ⟨sum,notSame⟩
  unfold Conserves at sum
  have different : a.left≠b.left := by
    intro h
    have same : a.right=b.right := by omega
    cases a; cases b; simp_all
  by_cases h : a.left<b.left
  · exact ⟨.left,b.left-a.left,(movement ..).mpr ⟨by omega,.inl ⟨rfl,by omega,by omega⟩⟩⟩
  exact ⟨.right,a.left-b.left,(movement ..).mpr ⟨by omega,.inr ⟨rfl,by omega,by omega⟩⟩⟩

theorem unique (k a b s n r m) (p : consistent k a b s n) (q : consistent k a b r m) :
    s=r ∧ n=m := by
  rw [movement] at p q
  rcases p with ⟨hn,⟨rfl,u,y⟩|⟨rfl,u,y⟩⟩ <;>
    rcases q with ⟨hm,⟨rfl,v,_z⟩|⟨rfl,v,_z⟩⟩ <;> simp <;> omega

theorem bilateral (k) :
    shifts ⟨2,2⟩ ⟨3,3⟩=(1,1) ∧
    ¬∃ s n, consistent k ⟨2,2⟩ ⟨3,3⟩ s n := by
  rw [change]
  exact ⟨rfl,by simp [Conserves]⟩
end Dogma.Gain.Author
