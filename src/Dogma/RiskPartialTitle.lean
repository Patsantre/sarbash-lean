import Dogma.RiskPartial
set_option autoImplicit false
namespace Dogma.Indemnify.Title.Partial
def last (f a p w es e) := do
  let v ← run f a p w (es++[e])
  if e.time.through w.cut then
    let s := walk f p v.1 (start f) (seen w es)
    assign f p (limit f v.1 s e) s e
  else none

def Transition (f : File) (a : Act) (p : Extent) (w : Window) es (e : Item Delivery)
    (z : Cession.Share) :=
  ∃ n, gross f w=some n ∧ admitted f a w (es++[e]) n=true ∧ e.time.through w.cut=true ∧
    let s := walk f p n (start f) (seen w es)
    let due := limit f n s e
    sameCase f=true ∧ f.wrongful=true ∧ f.sameLoss=true ∧
      Qualifies (obligation f.terms due) e ∧ f.damage.since.through e.time=true ∧
      0<s.retained ∧ 0<request p due s e ∧
      Cession.Split (prior f s) (source f p due s e).move (min s.retained (request p due s e)) z

theorem changed (f a p w es e z) : last f a p w es e=some z ↔ Transition f a p w es e z := by
  simp only [last,bind,Option.bind_eq_some,Defects.if_result,Transition]
  constructor
  · rintro ⟨⟨n,t⟩,h,m,x⟩
    obtain ⟨u,b,_⟩ := (account ..).mp h
    exact ⟨n,u,b,m,(passes ..).mp x⟩
  rintro ⟨n,u,b,m,g⟩
  exact ⟨(n,_),(account ..).mpr ⟨u,b,rfl⟩,m,(passes ..).mpr g⟩

theorem asPaid (f a w es e z) (h : last f a .proportional w es e=some z) :
    Established f a ∧ ∃ n, gross f w=some n ∧
      let s := walk f .proportional n (start f) (seen w es)
      z.acquired.b.units =
        min s.retained (min (min (f.damage.gross-s.recovery) (n-s.covered)) e.what.units) ∧
      z.acquired.b.debtor=f.original.b.debtor ∧ z.acquired.b.creditor=provider f := by
  obtain ⟨n,d,k,_,_,_,_,u,v,_,_,_,r,_,_⟩ := (changed ..).mp h
  simp only [admitted,Bool.and_eq_true,and_assoc] at k
  have a1 := (refers_iff ..).mp k.1
  have side : addressee f f.damage.gross e=.coverage := (route ..).mpr ⟨v,by
    rw [← direct_iff] at u ⊢
    exact u⟩
  refine ⟨a1,n,d,?_⟩
  dsimp only [request] at r
  simp [r,prior,source,amountPaid f n _ e side]
end Dogma.Indemnify.Title.Partial
