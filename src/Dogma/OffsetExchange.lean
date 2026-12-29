import Dogma.OffsetRegister
set_option autoImplicit false
namespace Dogma.Offset.Register.Exchange



def event (x : Item Delivery) : Event := ⟨x.uid,x.deal,x.time,.payment x.what⟩

def Fits (r : Registry) (s : Ledger) (x : Item Delivery) :=
  ∃ a start, r.rights x.what.forKey=some a ∧ r.born x.what.forKey=some start ∧
    Recorded r a start ∧ start.through x.time=true ∧ Qualifies a.b x ∧
    used s x.what.forKey + x.what.units ≤ a.b.units

def paid (x : Item Delivery) := Change.paid x.what.forKey x.what.units

theorem payment (r p s x c) :
    step r p s (event x)=some c ↔ Fits r s x ∧ c=paid x := by
  rw [step_iff]
  simp only [event,inspect,cash_iff]
  constructor
  · rintro ⟨⟨a,t,h,k,reg,start,q,_,eq⟩,ok⟩
    subst c
    obtain ⟨_,b,hb,sum⟩ := (within_iff ..).mp ok
    cases Option.some.inj (hb.symm.trans h)
    exact ⟨⟨a,t,h,k,reg,start,q,sum⟩,rfl⟩
  · rintro ⟨⟨a,t,h,k,reg,start,q,sum⟩,rfl⟩
    have e := q.2.1
    have bound : x.what.units ≤ room s a := by unfold room; rw [← e]; omega
    exact ⟨⟨a,t,h,k,reg,start,q,bound,rfl⟩,(within_iff ..).mpr ⟨q.2.2.2,a,h,sum⟩⟩

theorem pair (r p s x y z) (other : x.what.forKey ≠ y.what.forKey) :
    run r p s [event x,event y]=some z ↔ Fits r s x ∧ Fits r s y ∧
      z=apply (apply s (paid x)) (paid y) := by
  have stable : Fits r (apply s (paid x)) y ↔ Fits r s y := by
    simp [Fits,used,paid,apply,Ne.symm other]
  simp only [run,Option.bind_eq_some,payment,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩
    exact ⟨a,stable.mp b,e.symm⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨stable.mpr b,rfl⟩,rfl⟩

theorem equalUse (s : Ledger) (i a b n : Key) (ne : a ≠ b) (j : Key) :
    used (apply (apply (apply s (.stop i)) (.paid a n)) (.paid b n)) j =
    used (apply s (.net i a b n)) j := by
  by_cases ja : j=a
  · subst j; simp [used,apply,ne]; omega
  by_cases jb : j=b
  · subst j; simp [used,apply,Ne.symm ne]; omega
  simp [used,apply,ja,jb]

theorem sameBalances (r : Registry) (s : Ledger) (i a b n : Key) (ne : a ≠ b) (j : Key) :
    left r (apply (apply (apply s (.stop i)) (.paid a n)) (.paid b n)) j =
    left r (apply s (.net i a b n)) j := by
  simp only [left,room,equalUse s i a b n ne]

theorem route (s : Ledger) (i a b n : Key) (ne : a ≠ b) (pos : 0<n) :
    let via := apply (apply (apply s (.stop i)) (.paid a n)) (.paid b n)
    let net := apply s (.net i a b n)
    via.money a > net.money a ∧ via.money b > net.money b ∧
      via.offset a < net.offset a ∧ via.offset b < net.offset b := by
  simp [apply,ne,Ne.symm ne,Nat.lt_add_of_pos_right pos]




theorem comparison (r q : Registry) (same : r.rights=q.rights) (p s e i)
    (x y : Item Delivery) (other : x.what.forKey ≠ y.what.forKey)
    (equal : x.what.units=y.what.units)
    (blocked : step r p s e=some (.stop i))
    (effective : step q p s e=some (.net i x.what.forKey y.what.forKey x.what.units))
    (z z' : Ledger)
    (first : run r p s [e,event x,event y]=some z)
    (second : run q p s [e]=some z') :
    (∀ j, left r z j=left q z' j) ∧ z.money x.what.forKey > z'.money x.what.forKey ∧
    z.money y.what.forKey > z'.money y.what.forKey ∧ z.offset x.what.forKey < z'.offset x.what.forKey ∧
    z.offset y.what.forKey < z'.offset y.what.forKey := by
  rw [run,blocked] at first
  change run r p (apply s (.stop i)) [event x,event y]=some z at first
  rw [run,effective] at second
  change some (apply s (.net i x.what.forKey y.what.forKey x.what.units))=some z' at second
  obtain ⟨⟨_,_,_,_,_,_,good,_⟩,_,out⟩ := (pair _ _ _ _ _ _ other).mp first
  have pos := good.2.2.2
  subst z
  cases Option.some.inj second
  simp only [paid,← equal]
  refine ⟨?_,route s i x.what.forKey y.what.forKey x.what.units other pos⟩
  intro j
  rw [sameBalances r s i x.what.forKey y.what.forKey x.what.units other j]
  simp only [left,same]


theorem liquidity (x y n m : Nat) (first : n≤x) (next : m≤y+n) :
    ((x-n)+m=x ∧ (y+n)-m=y) ↔ n=m := by omega

end Dogma.Offset.Register.Exchange
