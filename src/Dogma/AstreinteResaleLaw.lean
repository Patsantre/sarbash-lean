import Dogma.AstreinteResale
set_option autoImplicit false
namespace Dogma.Injury.Resale.After
open Redress Nature.Choice.Act
open Chattel.Trials (a breach)

theorem directRelay {h q n xs y} (a : together h q n xs=some y) :
    h.relay.day=h.arrival.day ∧ h.relay.pos=h.arrival.pos+1 := by
  obtain ⟨a,z,v⟩ := y
  obtain ⟨_,k⟩ := (both ..).mp a
  obtain ⟨⟨_,_,_,_,_,_,_,p⟩,_⟩ := (liability ..).mp k
  rw [p]; exact ⟨rfl,rfl⟩

theorem unsupported (h q n xs)
    (a : h.relay.day≠h.arrival.day ∨ h.relay.pos≠h.arrival.pos+1) :
    together h q n xs=none := by
  cases e : together h q n xs with
  | none => rfl
  | some y =>
    obtain ⟨d,k⟩ := directRelay e
    rcases a with p|p <;> contradiction

theorem recovery {h asked n xs v z m} (g : together h asked n xs=some (v,z,some m)) :
    let b := h.second
    b.debtor=a.debt.creditor ∧ b.creditor≠a.debt.debtor ∧
    b.object=a.debt.object ∧ b.deal≠a.debt.deal ∧
    deadline.earlier h.relay=true ∧ (Fault.Trials.day 10).earlier h.arrival=true ∧
    (h.canUseStock=true → h.stock=0) ∧ h.causal=true ∧ h.liable=true ∧
    ∃ u, assessed h=some u ∧ u%10000=0 ∧ z.credited+z.openAmount=u/10000 ∧
      m≤z.credited+z.openAmount := by
  obtain ⟨_,k⟩ := (both ..).mp g
  obtain ⟨q,_,u,w,b,rfl,j⟩ := (liability ..).mp k
  obtain ⟨_,_,d,_,_,_,_,_,o,x,y,_⟩ := (covered_iff ..).mp q.1
  obtain ⟨l,e,_,s,_,amount⟩ := (Redress.demand_iff ..).mp j
  obtain ⟨r,a1,_,due⟩ := (Redress.cause ..).mp e
  obtain ⟨_,_,_,_,_,_,connected,_⟩ := r
  obtain ⟨t0,t1,_,p,i⟩ := (fail h).mp connected
  refine ⟨x,y,o,d,t0,t1,p,i,a1,u,w,b,exposure ..,?_⟩
  rw [exposure]
  subst l
  change u/10000-s=m at amount
  omega

theorem notAgain (h n k xs z d) (w : claim h xs=some (z,d)) (t : assessed h=some n)
    (zpaid : z.credited=k) : k+z.openAmount=n/10000 := by
  obtain ⟨_,_,r,u,_,rfl,_⟩ := (liability ..).mp w
  obtain rfl := Option.some.inj (u.symm.trans t)
  rw [←zpaid,exposure]

theorem rights (h asked n xs z) :
    (∃ a,together h asked n xs=some (a,z)) ↔
    (∃ a,statement Nature.Trials.reading .principles (record h asked n) today xs=some a) ∧
      claim h xs=some z := by
  simp only [both]
  exact ⟨fun ⟨a,x,y⟩ => ⟨⟨a,x⟩,y⟩,fun ⟨⟨a,x⟩,y⟩ => ⟨a,x,y⟩⟩

theorem distinct (h q n e k) :
    ¬ (Qualifies (duty (record h q n) today) e ∧ Qualifies (newDuty breach (damages h k)) e) ∧
    ¬ (Qualifies (duty (record h q n) today) e ∧ Qualifies (seller h k) e) ∧
    ¬ (Qualifies (newDuty breach (damages h k)) e ∧ Qualifies (seller h k) e) := by
  have i : ∀ (x y : Bond), x.key≠y.key → ¬(Qualifies x e ∧ Qualifies y e) :=
    fun _ _ j z => j (z.1.2.1.symm.trans z.2.2.1)
  exact ⟨i _ _ (by change 22≠43;decide),i _ _ (by change 22≠17;decide),i _ _ (by change 43≠17;decide)⟩

theorem noMix (h q n xs e a b) (v : Qualifies (duty (record h q n) today) e) :
    volume (seller h a) today (e::xs)=volume (seller h a) today xs ∧
    volume (newDuty breach (damages h b)) today (e::xs)=
      volume (newDuty breach (damages h b)) today xs := by
  have one := (distinct h q n e a).2.1
  have two := (distinct h q n e b).1
  simp only [volume]
  rw [if_neg (fun x => one ⟨v,(direct_iff ..).mp x.2⟩),if_neg (fun x => two ⟨v,(direct_iff ..).mp x.2⟩)]
  simp

end Dogma.Injury.Resale.After
