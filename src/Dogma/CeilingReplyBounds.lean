import Dogma.CeilingReplyDelay



set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Reply
open Review (Dates)
open Delay (episode)

def Computed (f : Input) (d : Terms) (w : Dates) (i : Nat) : Prop :=
  d.dayClosed=.yes ∧ Delay.base f.x w f.cut d.data=true ∧
  Overdue.Period.bill .quotation (episode f.x w f.cut d.data) d.data.liability
    d.data.rates d.data.scale d.data.year=some i

def Loss (f : Input) (d : Terms) (w : Dates) (l : Nat) : Prop :=
  ∃ p, d.data.proof=some p ∧ Overdue.Period.Damage.proved (episode f.x w f.cut d.data) p=true ∧ p.loss.units=l

theorem money_iff (f d w n a b k i j c) :
    (run f d).consequence=some (⟨w,n,a,b,k,.delay⟩,some (i,some j,c)) ↔
    period f=some w ∧ Proper (desk f) ∧ f.x.request.requested=n ∧
    History f ∧ within f w=a ∧ received f=b ∧ n-b=k ∧
    Survives f ∧ f.clock=.common ∧ a<n ∧ w.last<f.cut.day ∧
    Computed f d w i ∧ (∃ l, Loss f d w l ∧ i+j=max i l) ∧
    Delay.ceiling f.x d.reach d.blame (i+j)=c := by
  rw [delayed]
  have e : (if d.dayClosed=.yes then Delay.account f.x w f.cut d.data d.reach d.blame
      else none)=some (i,some j,c) ↔
      Computed f d w i ∧ (∃ l, Loss f d w l ∧ i+j=max i l) ∧
      Delay.ceiling f.x d.reach d.blame (i+j)=c := by
    by_cases h : d.dayClosed=.yes
    · rw [if_pos h,Delay.net]
      simp only [Computed,h,true_and,and_assoc]
      constructor
      · rintro ⟨x,y,⟨p,u,v,t⟩,r⟩
        exact ⟨x,y,⟨p.loss.units,⟨p,u,v,rfl⟩,by omega⟩,r⟩
      · rintro ⟨x,y,⟨_,⟨p,u,v,rfl⟩,t⟩,r⟩
        exact ⟨x,y,⟨p,u,v,by omega⟩,r⟩
    · simp [h,Computed]
  rw [e]



theorem interestOnly (f d w n a b k i c)
    (h : position f=some ⟨w,n,a,b,k,.delay⟩) :
    (run f d).consequence=some (⟨w,n,a,b,k,.delay⟩,some (i,none,c)) ↔
    Computed f d w i ∧ (¬∃ l, Loss f d w l) ∧ Delay.ceiling f.x d.reach d.blame i=c := by
  rw [assessed]
  have u : (∃ l, Loss f d w l) ↔
      ∃ p, d.data.proof=some p ∧ Overdue.Period.Damage.proved (episode f.x w f.cut d.data) p=true :=
    ⟨fun ⟨_,p,z,v,_⟩ => ⟨p,z,v⟩,fun ⟨p,z,v⟩ => ⟨_,p,z,v,rfl⟩⟩
  rw [u]
  by_cases q : d.dayClosed=.yes
  · cases e : Delay.base f.x w f.cut d.data with
    | false => simp [h,price,q,Delay.account,e,Computed]
    | true =>
      simp only [h,price,if_pos q,Delay.account,e,if_true,Computed,q,true_and,
        Option.map_eq_some',Prod.mk.injEq]
      rw [← and_assoc,← Overdue.Period.Damage.unsupported .offset]
      constructor
      · rintro ⟨⟨_,_⟩,r,rfl,rfl,v⟩
        exact ⟨r,v⟩
      · rintro ⟨r,v⟩
        exact ⟨⟨i,none⟩,r,rfl,rfl,v⟩
  · simp [h,price,q,Computed]



def gross (i l s : Nat) :=
  Ceiling.total .moneyOnly ⟨true,true,true,false,false,i,s,l-s⟩

theorem splitSum (i l s : Nat) (h : s≤l) :
    gross i l s=max i s+(l-s) ∧
    gross i l s+min i s=i+l ∧ gross i l s-i=l-min i s := by
  simp only [gross,Ceiling.single,accrued,damages]
  simp
  omega

def band (i l low high : Nat) : Option (Nat × Nat) :=
  if low≤high ∧ high≤l then some (i+l-min i high,i+l-min i low) else none


theorem sharp (i l low high m : Nat) (a : low≤high) (b : high≤l) :
    (∃ s, low≤s ∧ s≤high ∧ gross i l s=m) ↔
    i+l-min i high≤m ∧ m≤i+l-min i low := by
  constructor
  · rintro ⟨s,u,v,rfl⟩
    have := (splitSum i l s (by omega)).2.1
    omega
  · rintro ⟨u,v⟩
    let s := max low (i+l-m)
    have p : low≤s := Nat.le_max_left ..
    have q : s≤high := by dsimp [s]; omega
    have y := (splitSum i l s (by omega)).2.1
    refine ⟨s,p,q,?_⟩
    dsimp [s] at *
    omega

theorem range (i l m : Nat) :
    (∃ s, s≤l ∧ gross i l s=m) ↔ max i l≤m ∧ m≤i+l := by
  have h := sharp i l 0 l m (Nat.zero_le _) (Nat.le_refl _)
  simp only [Nat.zero_le,true_and] at h
  rw [h]
  omega


theorem marginal (i l j : Nat) :
    i+j=max i l ↔ j=l-i ∧ (j=0 ↔ l≤i) ∧ (0<j ↔ i<l) ∧
      i+j=gross i l l ∧ j+min i l=l := by
  have := (splitSum i l l (Nat.le_refl _)).1
  omega



def sensitivity (f : Input) (d : Terms) (lo hi : Nat) := do
  let (z,some (i,some _,_)) ← (run f d).consequence | none
  let p ← d.data.proof
  if z.stage=State.delay then band i p.loss.units lo hi else none

theorem lower (f d w n a b k i j c)
    (h : (run f d).consequence=some (⟨w,n,a,b,k,.delay⟩,some (i,some j,c))) :
    ∃ l, Loss f d w l ∧ sensitivity f d 0 l=some (i+j,i+l) ∧
      (∀ m, (∃ s, s≤l ∧ gross i l s=m) ↔ i+j≤m ∧ m≤i+l) ∧
      j+min i l=l ∧ (0<j ↔ i<l) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨l,y,u⟩,_⟩ := (money_iff ..).mp h
  refine ⟨l,y,?_,fun m => by rw [range,u],by omega,by omega⟩
  obtain ⟨p,e,_,rfl⟩ := y
  simp [sensitivity,h,e,band]
  omega




structure Collection where
  origin : Bond
  finding : Key
  throughDate : Moment
  act : Moment
  effective : Evidence
  ordered : Nat
  transfer : Item Ledger.Payment

def matchesAct (f : Input) (d : Terms) (q : Collection) (asOf : Moment) (cap : Nat) :=
  q.origin=Delay.debt f.x ∧ q.finding=d.data.finding ∧ q.throughDate=f.cut ∧
  f.cut.earlier q.act=true ∧ q.effective=.yes ∧ q.ordered≤cap ∧
  q.act.through q.transfer.time=true ∧
  Ledger.applyTo f.x.d.text f.x.request.main.demand asOf q.transfer=true ∧
  q.transfer.what.units≤q.ordered ∧ q.transfer.uid≠f.x.request.main.demand ∧
  f.x.paid.all (fun e => e.uid != q.transfer.uid)=true

instance (f d q t c) : Decidable (matchesAct f d q t c) := by
  unfold matchesAct
  infer_instance

def collected (f : Input) (d : Terms) (q : Collection) (asOf : Moment) := do
  let (z,some (_,_,some cap)) ← (run f d).consequence | none
  if z.stage=State.delay ∧ matchesAct f d q asOf cap then
    some (q.ordered,q.transfer.what.units)
  else none

theorem collected_iff (f d q t a b) : collected f d q t=some (a,b) ↔
    ∃ z i j cap, (run f d).consequence=some (z,some (i,j,some cap)) ∧
      z.stage=.delay ∧ matchesAct f d q t cap ∧ q.ordered=a ∧ q.transfer.what.units=b := by
  cases h : (run f d).consequence with
  | none => simp [collected,h]
  | some p =>
    obtain ⟨z,_|⟨i,j,_|c⟩⟩ := p
    · simp [collected,h]
    · simp [collected,h]
    · by_cases e : z.stage=.delay ∧ matchesAct f d q t c <;>
        simp [collected,h,e,and_assoc] <;> try simp_all

theorem collected_le (f d q t a b) (h : collected f d q t=some (a,b)) :
    0<b ∧ b≤a ∧ ∃ z i j cap, (run f d).consequence=some (z,some (i,j,some cap)) ∧ a≤cap := by
  obtain ⟨z,i,j,c,e,_,m,rfl,rfl⟩ := (collected_iff ..).mp h
  obtain ⟨_,_,_,_,_,u,_,p,r,_⟩ := m
  obtain ⟨_,_,_,_,_,_,_,_,v⟩ := (Ledger.post_iff ..).mp p
  exact ⟨v,r,z,i,j,c,e,u⟩

end Dogma.Guarantee.Ceiling.Reply
