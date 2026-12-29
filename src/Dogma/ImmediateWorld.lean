import Dogma.ImmediateRights
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

theorem oneCase (i x s r u o) (ok : combine i x s r=.ok (u,o)) :
    ∃ z a, Channel x s a ∧ a.discharge=x.discharge ∧ a.source=x.repeatAt ∧
      Integrated.Recorded i z ∧ z.passes strict=true ∧ Required z x.discharge u.duty ∧
      Relevant i x.discharge u.duty s ∧
      extract z a=.ok o.episode ∧ o.episode.obligation=u.duty ∧
      o.episode.second.id=x.repeatAt ∧ o.possible≠[] ∧
      ∀ p, p ∈ o.possible ↔ ∃ w, Public.Realizable z a o.episode w ∧ MayClaim r w p := by
  obtain ⟨_,h,⟨a,e,k⟩,link,live⟩ := (together_iff ..).mp ok
  obtain ⟨z,rec,passed,obs⟩ := (public_iff ..).mp k
  have keys : a.discharge=x.discharge ∧ a.source=x.repeatAt := by
    rcases e.2.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩
  have orig : extract z a=.ok o.episode := by
    cases q : extract z a with
    | error => simp [observe,bind,Except.bind,q] at obs
    | ok t =>
      simp [observe,bind,Except.bind,pure,Except.pure,q] at obs
      subst o; rfl
  have extra : ∀ z a (e : Episode), extract z a=.ok e → e.second.id=a.source := by
    intro y b g hit
    simp only [extract,bind,Except.bind,pure,Except.pure] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    rename_i p _
    simp at p
    exact p.1.2
  obtain ⟨y,b,other,accepted,need,related,rfl⟩ := (checked ..).mp ((records ..).mp h)
  have ev : Integrated.evaluate i strict=.ok z := Integrated.graph.mpr ⟨rec,passed⟩
  have ev' : Integrated.evaluate i strict=.ok y := Integrated.graph.mpr ⟨other,accepted⟩
  have eq : y=z := Except.ok.inj (ev'.symm.trans ev)
  subst y
  refine ⟨z,a,e,keys.1,keys.2,rec,passed,need,related,orig,link,
    (extra _ _ _ orig).trans keys.2,live,?_⟩
  intro p
  rw [answers_iff _ _ _ _ obs]
  simp only [Public.Realizable,Positions.actual _ _ _ orig]



def qualified (z : Integrated.Report) (s : Supplement) (d : Duty) (e : Event) :=
  Positions.restrict (instant d.paid) (instant e) s.dispatch s.delivery (originalFile z s d e)

theorem unchanged (z) (s : Supplement) (d e time p q) (later : earlier (instant e) time=true) :
    qualified z {s with delivery:=.made time p} d e=
    qualified z {s with delivery:=.made time q} d e := by
  have no : earlier time (instant e)=false := by
    rw [Bool.eq_false_iff]; simp [earlier] at later ⊢;omega
  simp only [qualified,originalFile,Step.atCut,no,Bool.false_eq_true,ite_false]
  rfl

end Dogma.Repeat.Immediate
