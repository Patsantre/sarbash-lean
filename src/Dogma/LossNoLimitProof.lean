import Dogma.LossNoLimit
set_option autoImplicit false
namespace Dogma.Personal.End.General.Damages.Amount
open Dogma.Redress Pleading

theorem evidence (x mode a v r ps n m) (h : money x mode a v r ps=some (n,m)) :
    Fault.award .business .text x.facts (cut x) x.loss=some (duty x) ∧
    (∃ s, Promise.recover x.terms (claim x) (cut x)=some s ∧
      s.asset=.money x.loss.currency ∧ s.qty=min x.loss.units (bound x mode).security.surety.cap) ∧
    (∀ p ∈ x.paid, x.loss.atTime.earlier p.time=true ∧
       p.time.earlier (cut x)=true ∧ Qualifies (duty x) p) := by
  obtain ⟨l,_,⟨u,c,d,e,f,g⟩,_,q,_⟩ := (money_iff ..).mp h
  obtain ⟨s,w⟩ := (Promise.Natural.possible_iff ..).mpr ⟨e,f,g⟩
  have source := terms x mode l
  simp only [links,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at l
  refine ⟨(Fault.attach ..).mpr ⟨u,c,d,rfl⟩,⟨s,w,?_⟩,?_⟩
  · rw [((Promise.recover_iff ..).mp w).2.2]
    rcases source with ⟨rfl,t⟩|⟨rfl,t⟩ <;>
      simp [Promise.amount,Promise.prepare,Promise.Natural.damage,l.1.2,t,bound]
  · intro p i
    have j := q.2.1.2.2 p i
    exact ⟨l.2 p i,j.2,j.1⟩

theorem acted {x mode a v r ps n m} (h : money x mode a v r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, Timed x a v p ∧ p.original=x.security.original.key ∧
      p.currency=x.loss.currency ∧ p.paper.debt=x.loss.id ∧
      x.loss.atTime.through p.paper.sent=true ∧
      addressed (monetary (bound x mode)).surety p.paper=true ∧
      timely r (cut x) p.paper=true ∧ ∃ j, p.paper.lo≤j ∧ j<p.paper.hi ∧
        j<(bound x mode).security.surety.cap ∧
        Windup.Security.eligible (support (monetary (bound x mode)) (account x)) j=true := by
  obtain ⟨_,_,_,_,b⟩ := (money_iff ..).mp h
  obtain ⟨_,j,l,w,c⟩ := (exception_iff ..).mp
    ⟨n,m,(evaluate_iff ..).mpr b,pos⟩
  rcases c with c|⟨_,d,mem,t⟩
  · contradiction
  obtain ⟨p,i,y,o,u,e,z,rfl⟩ := (petitions_iff ..).mp mem
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉,t₀,t₁⟩ := t
  refine ⟨p,i,y,o,u,e,z,?_,?_,j,t₀,t₁,l,w⟩
  · simp only [addressed,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨b₁,b₂⟩,b₃⟩,b₄⟩,b₅⟩,b₆⟩,b₇⟩
  · simp only [timely,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨b₈,b₉⟩

theorem needed {x mode a r ps n m}
    (h : money x mode a .proved r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, Basis x p.paper.sent ∧ a.established.through p.paper.sent=true ∧
       timely r (cut x) p.paper=true := by
  obtain ⟨p,i,y,_,_,_,_,_,t,_⟩ := acted h pos
  exact ⟨p,i,y.1,y.2 rfl,t⟩

theorem afterStart {x mode a r ps n m}
    (h : money x mode a .effective r ps=some (n,m)) (pos : 0<n) :
    ∃ p ∈ ps, x.terms.signed.through p.paper.sent=true ∧
      x.terms.guaranty.effectiveFrom≤p.paper.sent.day ∧
      x.terms.guaranty.activeOn p.paper.sent.day=true := by
  obtain ⟨p,i,⟨y,_⟩,_⟩ := acted h pos
  rw [Allowed] at y
  obtain ⟨_,_,sig,_,day,_,live,_⟩ := y.1
  exact ⟨p,i,sig,day,live⟩

theorem once (x mode a v r ps n m) :
    money x mode a v r (ps++ps)=some (n,m) ↔ money x mode a v r ps=some (n,m) := by
  have h (us vs : List Petition) : petitions x a v (us++vs)=
      petitions x a v us ++ petitions x a v vs := by
    unfold petitions papers
    induction us with
    | nil => simp
    | cons p l ih =>
      cases z : valid x a v p <;> cases j : relevant x .liquidation p <;> simp [List.filter,z,j,ih]
  rw [money_iff,money_iff]
  simp only [RightAt,h,Permitted,Windup.Security.preserves]

theorem old (x a v r ps) (d : Dated x a)
    (onTime : ∀ p ∈ ps, v=.proved → a.established.through p.paper.sent=true) :
    money x .contractual a v r ps = cash x v r ps := by
  have k (p) (u : p ∈ ps) : valid x a v p=use x v p := by
    by_cases h : v=.proved
    · simp [valid,h,onTime p u h]
    · simp [valid,h]
  have eq : ps.filter (valid x a v)=select x v ps := by
    unfold select
    clear onTime
    induction ps with
    | nil => rfl
    | cons p l ih =>
      have t := k p (List.mem_cons_self ..)
      have q := ih (fun y i => k y (List.mem_cons_of_mem _ i))
      simp [List.filter,t,q]
  simp [money,cash,resolve,readyAt,ready,agreement,(dates ..).mpr d,bound,petitions,eq]

end Dogma.Personal.End.General.Damages.Amount
