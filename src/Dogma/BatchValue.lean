import Dogma.Lawsuit




set_option autoImplicit false
namespace Dogma.Exchange.Batch.Equivalent

def capNow (o : Order) (z : Totals) := min (openPrice o z) (deficiency o z)

theorem measured (o xs z t) (q : totals o xs t=some z)
    (h : active o z t) (d : o.rules={}) (r : Remedy) :
    view .author r o xs t=some (.fixed (capNow o z)) ∧
    (exercise r (openPrice o z) (capNow o z)).kept=acceptedValue o z - z.paid := by
  constructor
  · simp only [view,q,Option.map,author_limit _ _ _ _ h]
    cases r <;> simp [d,ceiling,cap,capNow]
  · cases r <;> exact compensation _ _ _ _ q

theorem single (o xs z t n h k)
    (q : totals o xs t=some z) (div : divisible o=true)
    (given : reserved o xs t .seller h=some k) :
    sue .accepted o {} xs t {} (priceClaim o n) h=some .pass ↔
      EventKeys.Unique (trialKeys xs {} h t) ∧ 0<n ∧ mature o z t=true ∧
      z.paid + k + n ≤ o.cash.units ∧ z.paid + n ≤ acceptedValue o z := by
  have money := (received_iff ..).mpr ((totals_iff ..).mp q).2.2
  have law := (author_rule o xs z t {} n).1
  simp only [sue_iff,← totals_iff,q,Option.some.injEq]
  simp [coveredClaim,div,Passes,priceClaim,sued,basedOnAcceptance,input,money,given,law,and_assoc]

theorem limited (o xs z t h k)
    (q : totals o xs t=some z) (a : active o z t) (d : o.rules={})
    (given : reserved o xs t .seller h=some k) :
    k ≤ capNow o z := by
  have atCut : sideLimit o xs t .seller = some (capNow o z) := by
    simp [sideLimit,limitAt,(measured _ _ _ _ q a d .suspend).1]
  cases h with
  | none => simp [reserved] at given; omega
  | some e =>
    cases clock : e.delivery.time.through t with
    | false => simp [reserved,clock] at given; omega
    | true =>
      obtain ⟨_,_,x,y,_,w,_,_,eq⟩ := (reserved_iff _ _ _ _ _ _ clock).mp given
      rw [atCut,Option.some.injEq] at w
      omega

theorem exactPrice (o xs z t n h k)
    (q : totals o xs t=some z) (a : active o z t) (d : o.rules={})
    (given : reserved o xs t .seller h=some k) :
    sue .accepted o {} xs t {} (priceClaim o n) h=some .pass ↔
      EventKeys.Unique (trialKeys xs {} h t) ∧ 0<n ∧ n ≤ acceptedValue o z - z.paid := by
  have bound := limited _ _ _ _ _ _ q a d given
  unfold capNow at bound
  have eq := (parts _ _ _ _ q).1
  rw [single _ _ _ _ _ _ _ q a.1 given,a.2.1]
  constructor
  · rintro ⟨key,pos,_,_,b⟩
    exact ⟨key,pos,by omega⟩
  · rintro ⟨key,pos,b⟩
    exact ⟨key,pos,rfl,by omega,by omega⟩

theorem seller (o xs z t n) (q : totals o xs t=some z) (div : divisible o=true) :
    sue .accepted o {} xs t {} (priceClaim o n) none=some .pass ↔
      EventKeys.Unique (trialKeys xs {} none t) ∧ 0<n ∧ mature o z t=true ∧
      n ≤ acceptedValue o z - z.paid := by
  have eq := (parts _ _ _ _ q).1
  rw [single _ _ _ _ n none 0 q div rfl]
  constructor
  · rintro ⟨key,pos,due,_,b⟩
    exact ⟨key,pos,due,by omega⟩
  · rintro ⟨key,pos,due,b⟩
    exact ⟨key,pos,due,by omega,by omega⟩

end Dogma.Exchange.Batch.Equivalent
