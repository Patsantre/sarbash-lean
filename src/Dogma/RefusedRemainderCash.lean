import Dogma.RefusedRemainder



set_option autoImplicit false
namespace Dogma.RefusedRemainder
open PartnerDeal Secondary Secondary.Means.Instant
open Secondary.Means.Instant.Presentation.Members.Receipts (total)



def HistoryAt (b : Book) (d : Writ) (x : Case) (i n : Nat) : Prop :=
  Allocation (opening b x d) x.h.request.what.amount
    (between b x.a x.h.request.time (point x d)) i ∧
  window x d ≤ i ∧
  Allocation (stock b d x) (window x d) (between b x.a (point x d) d.time) n

theorem sizesAt {b d x} (ok : Bound b d x) :
    unpaidNow b d x ≤ stock b d x ∧ stock b d x ≤ opening b x d := by
  have h := balances ok
  omega

theorem firstPart {b d x} (ok : Bound b d x) (i : Nat) :
    (Allocation (opening b x d) x.h.request.what.amount
      (between b x.a x.h.request.time (point x d)) i ∧ window x d ≤ i) ↔
    max (window x d) (x.h.request.what.amount + stock b d x - opening b x d) ≤ i ∧
      i ≤ min x.h.request.what.amount (stock b d x) := by
  rw [allocation_iff _ _ _ _ (sizes ok).2.2,(balances ok).1,intersection_iff]
  omega

theorem intervals {b d x} (ok : Bound b d x) (i n : Nat) :
    HistoryAt b d x i n ↔
    max (window x d) (x.h.request.what.amount + stock b d x - opening b x d) ≤ i ∧
    i ≤ min x.h.request.what.amount (stock b d x) ∧
    window x d + unpaidNow b d x - stock b d x ≤ n ∧
    n ≤ min (window x d) (unpaidNow b d x) := by
  rw [HistoryAt,←and_assoc,firstPart ok i,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  have le : window x d ≤ stock b d x := by omega
  rw [allocation_iff _ _ _ _ le,(balances ok).2,intersection_iff]

theorem feasible {b d x} (ok : Bound b d x) (n : Nat) :
    (∃ i, HistoryAt b d x i n) ↔ window x d ≤ stock b d x ∧
      Intersection (stock b d x) (window x d) (unpaidNow b d x) n := by
  have s := sizes ok
  have t := sizesAt ok
  simp only [intervals ok,intersection_iff]
  constructor
  · rintro ⟨i,_,_,_⟩
    omega
  · intro h
    exact ⟨min x.h.request.what.amount (stock b d x),by omega⟩

theorem entire {b d x} (ok : Bound b d x) (all : window x d=stock b d x) (n : Nat) :
    (∃ i, HistoryAt b d x i n) ↔ n=unpaidNow b d x := by
  rw [feasible ok,intersection_iff,all]
  have h := (sizesAt ok).1
  omega

def ceilings (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources)
    (y : Option Title) (c : Bool × Bool) :=
  amounts p.treatment (stock b d x) (window x d) (stock b d x - unpaidNow b d x)
    (PartnerDeal.offset p b d x y c.1) (bankAmount b d x s c.2) (limit b d x)

def ruling (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources) (y : Option Title) :=
  Evidence.conclude ((choices s y).bind fun c => ends (ceilings p b d x s y c))
    (answerAt d.what.body.quantity)



def Attained (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources)
    (y : Option Title) (c : Bool × Bool) (z : Nat) : Prop :=
  ∃ i n m, HistoryAt b d x i n ∧
    max (PartnerDeal.offset p b d x y c.1) (bankAmount b d x s c.2) ≤ m ∧
    m ≤ PartnerDeal.offset p b d x y c.1 + bankAmount b d x s c.2 ∧
    min (limit b d x) (Means.access p.treatment n m)=z

def Possible (p : Policy) (b : Book) (d : Writ) (x : Case) (s : Sources)
    (y : Option Title) (q : Bool) : Prop :=
  ∃ c, Consistent s y c ∧ ∃ z, Attained p b d x s y c z ∧
    (q=true ↔ d.what.body.quantity ≤ z)

theorem ceilings_iff {b d x} (ok : Bound b d x) (fit : window x d ≤ stock b d x)
    (p s y c z) : (ceilings p b d x s y c).allows z=true ↔ Attained p b d x s y c z := by
  rw [ceilings,amounts_iff _ _ _ _ _ _ _ _ fit (Nat.sub_le ..)]
  simp only [course_iff _ _ _ _ fit (sizesAt ok).1]
  constructor
  · rintro ⟨n,k,h,g,rfl⟩
    obtain ⟨i,j⟩ := (feasible ok n).mpr ⟨fit,h⟩
    have u := (Means.all_unions _ _ _).mp ⟨k,g,rfl⟩
    exact ⟨i,n,_,j,u.1,u.2,rfl⟩
  · rintro ⟨i,n,m,h,l,r,rfl⟩
    obtain ⟨k,g,rfl⟩ := (Means.all_unions ..).mpr ⟨l,r⟩
    exact ⟨n,k,((feasible ok n).mp ⟨i,h⟩).2,g,rfl⟩

theorem answers {b d x} (ok : Bound b d x) (fit : window x d ≤ stock b d x)
    (p s y q) : (ruling p b d x s y).allows q=true ↔ Possible p b d x s y q := by
  have eq (z : Nat) : answerAt d.what.body.quantity z=q ↔
      (q=true ↔ d.what.body.quantity ≤ z) := by
    rw [eq_comm,Bool.eq_iff_iff,answerAt,decide_eq_true_eq]
  rw [ruling,Evidence.conclude_iff]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨c,f,j⟩ := Joint.collect.mp h
    obtain ⟨z,k,u⟩ := (ends_iff ..).mp ⟨a,j,e⟩
    exact ⟨c,(chosen ..).mp f,z,(ceilings_iff ok fit ..).mp k,(eq z).mp u⟩
  · rintro ⟨c,f,z,k,u⟩
    obtain ⟨a,j,e⟩ := (ends_iff ..).mpr ⟨z,(ceilings_iff ok fit ..).mpr k,(eq z).mpr u⟩
    exact ⟨a,Joint.collect.mpr ⟨c,(chosen ..).mpr f,j⟩,e⟩

def assessCash (p : Policy) (b : Book) (d : Presentation.Demand) (s : Sources) :
    Option Report := do
  let w := fromCash d
  let x ← select b w
  let y ← locate b x d.time s
  if window x w ≤ stock b w x then
    some ⟨account b x.a d.time,ruling p b w x s y⟩
  else none

def Valid (b : Book) (d : Presentation.Demand) (s : Sources) (x : Case) (y : Option Title) :=
  Ready b d s x y ∧ window x (fromCash d) ≤ stock b (fromCash d) x

theorem issued {b d s x y} (ok : Valid b d s x y) (p : Policy) :
    assessCash p b d s=some ⟨account b x.a d.time,ruling p b (fromCash d) x s y⟩ := by
  simp only [assessCash,(selected ..).mpr ok.1.1,bind,Option.bind,
    (located ..).mpr ok.1.2,if_pos ok.2]

theorem report_iff (p b d s r) : assessCash p b d s=some r ↔
    ∃ x y, Valid b d s x y ∧ Balances x.a.b.units (paid b x.a d.time) r.money ∧
      ∀ q, r.ruling.allows q=true ↔ Possible p b (fromCash d) x s y q := by
  constructor
  · simp only [assessCash,bind,Option.bind_eq_some,selected,located]
    rintro ⟨x,h,y,j,k⟩
    split at k
    · rename_i fit
      obtain rfl := Option.some.inj k
      exact ⟨x,y,⟨⟨h,j⟩,fit⟩,(PartnerDeal.balance ..).2.2,answers h fit p s y⟩
    · cases k
  · rintro ⟨x,y,h,g,u⟩
    have a : account b x.a d.time=r.money := (settle_iff ..).mpr g
    have e := determined fun q => (answers h.1.1 h.2 p s y q).trans (u q).symm
    rw [issued h,a,e]

theorem missing_iff (p b d s) :
    assessCash p b d s=none ↔ ¬∃ x y, Valid b d s x y := by
  constructor
  · rintro h ⟨x,y,k⟩
    rw [issued k] at h
    cases h
  · intro h
    cases k : assessCash p b d s with
    | none => rfl
    | some r =>
      obtain ⟨x,y,v,_⟩ := (report_iff ..).mp k
      exact (h ⟨x,y,v⟩).elim



theorem inhabited {b d x} (ok : Bound b d x) (fit : window x d ≤ stock b d x)
    (p s y) : (∃ q, (ruling p b d x s y).allows q=true) ↔ ∃ c, Consistent s y c := by
  simp only [answers ok fit]
  constructor
  · rintro ⟨_,c,g,_⟩
    exact ⟨c,g⟩
  · rintro ⟨c,g⟩
    have h := (sizesAt ok).1
    obtain ⟨i,j⟩ := (feasible ok (min (window x d) (unpaidNow b d x))).mpr
      ⟨fit,(intersection_iff ..).mpr (by omega)⟩
    let m := PartnerDeal.offset p b d x y c.1 + bankAmount b d x s c.2
    let z := min (limit b d x) (Means.access p.treatment
      (min (window x d) (unpaidNow b d x)) m)
    exact ⟨decide (d.what.body.quantity ≤ z),c,g,z,⟨i,_,m,j,by dsimp [m]; omega,
      Nat.le_refl _,rfl⟩,by simp⟩



theorem refines {p b d x s y q} (ok : Bound b d x) (h : Possible p b d x s y q) :
    PartnerDeal.Reading p b d x s y q := by
  obtain ⟨c,g,z,⟨i,n,m,a,l,r,rfl⟩,ans⟩ := h
  obtain ⟨k,w,rfl⟩ := (Means.all_unions ..).mpr ⟨l,r⟩
  refine ⟨c,g,n,k,?_,w,?_⟩
  · have t := (intervals ok _ _).mp a
    have u := sizesAt ok
    have v := (sizes ok).2
    rw [PartnerDeal.later,←Means.path_iff,Means.path,decide_eq_true_eq]
    unfold unpaidNow at t u
    omega
  · rw [eq_comm,Bool.eq_iff_iff,decide_eq_true_eq]
    exact ans

theorem unchanged {b d x s y} (ok : Ready b d s x y)
    (same : stock b (fromCash d) x=opening b x (fromCash d)) (p : Policy) :
    assessCash p b d s=PartnerDeal.cash p b d s := by
  have fit := Nat.le_trans (sizes ok.1).2.1 (sizes ok.1).2.2
  rw [issued ⟨ok,same.symm ▸ fit⟩,given p ok]
  simp only [ruling,answer,ceilings,PartnerDeal.range,unpaidNow,later,same]



def band (amount cap lo hi : Nat) : Evidence :=
  if amount ≤ min cap lo then .yes else
  if amount ≤ min cap hi then .unknown else .no

theorem band_iff (a cap lo hi : Nat) (h : lo ≤ hi) (q : Bool) :
    (band a cap lo hi).allows q=true ↔
      ∃ n, lo ≤ n ∧ n ≤ hi ∧ (q=true ↔ a ≤ min cap n) := by
  cases q <;> unfold band <;> split <;> try split
  all_goals simp only [Evidence.allows, Bool.not_false, Bool.not_true,
    Bool.false_eq_true,eq_self_iff_true,true_iff,false_iff]
  all_goals first | exact ⟨lo,by omega⟩ | exact ⟨hi,by omega⟩ |
    (rintro ⟨n,_,_,_⟩; omega)

theorem noSources {b d x s} (ok : Bound b d x) (fit : window x d ≤ stock b d x)
    (empty : s.bank.funds.amount=0) (perm : s.bank.order.permit≠.conflict) (p : Policy) :
    ruling p b d x s none = band d.what.body.quantity (limit b d x)
      (window x d + unpaidNow b d x - stock b d x) (min (window x d) (unpaidNow b d x)) := by
  have le := (sizesAt ok).1
  have bank (c : Bool × Bool) : bankAmount b d x s c.2=0 := by
    unfold bankAmount debit
    split <;> simp [empty]
  have compatible : ∃ c, Consistent s none c := by
    cases e : s.bank.order.permit with
    | yes => exact ⟨(false,true),rfl,by rw [e];rfl⟩
    | no | unknown => exact ⟨(false,false),rfl,by rw [e];rfl⟩
    | conflict => exact (perm e).elim
  apply determined
  intro q
  rw [answers ok fit,band_iff _ _ _ _ (by omega)]
  constructor
  · rintro ⟨c,_,z,⟨i,n,m,h,_,r,rfl⟩,ans⟩
    rw [bank] at r
    change m ≤ 0+0 at r
    have eq : m=0 := by omega
    rw [eq,(Means.endpoints p.treatment n 0).1] at ans
    have bounds := ((intervals ok i n).mp h).2.2
    exact ⟨n,bounds.1,bounds.2,ans⟩
  · rintro ⟨n,l,u,ans⟩
    obtain ⟨c,g⟩ := compatible
    obtain ⟨i,h⟩ := (feasible ok n).mpr ⟨fit,(intersection_iff ..).mpr ⟨l,u⟩⟩
    exact ⟨c,g,_,⟨i,n,0,h,by rw [bank]; exact Nat.le_refl _,Nat.zero_le _,
      by rw [(Means.endpoints p.treatment n 0).1]⟩,ans⟩

theorem everyUnit {b d s x} (ok : Valid b d s x none)
    (empty : s.bank.funds.amount=0) (perm : s.bank.order.permit≠.conflict) (p : Policy) :
    let w := fromCash d
    assessCash p b d s=some ⟨account b x.a d.time,band d.what.amount (limit b w x)
      (window x w + unpaidNow b w x - stock b w x) (min (window x w) (unpaidNow b w x))⟩ := by
  rw [issued ok,noSources ok.1.1 ok.2 empty perm]
  rfl



theorem full_iff {b d s x} (ok : Ready b d s x none)
    (all : window x (fromCash d)=stock b (fromCash d) x)
    (empty : s.bank.funds.amount=0) (perm : s.bank.order.permit≠.conflict)
    (p : Policy) (q : Bool) :
    assessCash p b d s=some ⟨account b x.a d.time,if q then .yes else .no⟩ ↔
      (q=true ↔ d.what.amount + paid b x.a d.time ≤ x.a.b.units ∧
        d.what.amount + own b (fromCash d) x ≤ x.g.link.bound) := by
  have pos : 0 < d.what.amount := (sizes ok.1).1
  have le := (sizesAt ok.1).1
  rw [everyUnit ⟨ok,Nat.le_of_eq all⟩ empty perm p,all,Nat.add_sub_cancel_left,
    Nat.min_eq_right le,Option.some.injEq,Report.mk.injEq,eq_self_iff_true,true_and]
  change (band _ (x.g.link.bound-own b (fromCash d) x)
    (x.a.b.units-paid b x.a d.time) (x.a.b.units-paid b x.a d.time) = _) ↔ _
  cases q <;> simp only [band] <;> split <;> simp <;> omega

end Dogma.RefusedRemainder
