import Dogma.PartnerDealCash




set_option autoImplicit false
namespace Dogma.RefusedRemainder
open PartnerDeal Secondary
open Secondary.Means.Instant (visibleHistory)
open Secondary.Capital (Entry)
open Secondary.Means.Instant.Presentation.Members.Receipts (total)


def Intersection (o a b n : Nat) : Prop :=
  ∃ left right neither, n + left = a ∧ n + right = b ∧
    n + left + right + neither = o

theorem intersection_iff (o a b n : Nat) :
    Intersection o a b n ↔ a+b-o ≤ n ∧ n ≤ min a b := by
  constructor
  · rintro ⟨l,r,k,_,_,_⟩
    omega
  · intro h
    exact ⟨a-n,b-n,o-(a+b-n),by omega,by omega,by omega⟩



def Allocation (o f : Nat) : List Entry → Nat → Prop
  | [], n => f ≤ o ∧ n=f
  | e::es, n => ∃ hit rest, hit ≤ f ∧ rest ≤ o-f ∧ hit+rest=min o e.what.units ∧
      Allocation (o-e.what.units) (f-hit) es n

theorem allocation_iff (o f : Nat) (es : List Entry) (n : Nat) (fit : f ≤ o) :
    Allocation o f es n ↔ Intersection o f (o-total es) n := by
  induction es generalizing o f with
  | nil =>
    rw [Allocation,intersection_iff,total]
    omega
  | cons e es ih =>
    rw [Allocation,intersection_iff,total]
    constructor
    · rintro ⟨u,v,hu,hv,h,h'⟩
      have k := (intersection_iff ..).mp ((ih (o-e.what.units) (f-u) (by omega)).mp h')
      omega
    · intro h
      let u := min (f-n) e.what.units
      have le : u ≤ min o e.what.units := by dsimp [u]; omega
      have rest : min o e.what.units-u ≤ o-f := by dsimp [u]; omega
      refine ⟨u,min o e.what.units-u,by dsimp [u]; omega,rest,by omega,?_⟩
      rw [ih _ _ (by omega),intersection_iff]
      dsimp [u]
      omega

theorem course_iff (o f b n : Nat) (hf : f ≤ o) (hb : b ≤ o) :
    Means.Course o f (o-b) 0 n n ↔ Intersection o f b n := by
  rw [←Means.path_iff,Means.path,decide_eq_true_eq,intersection_iff]
  omega




def point (x : Case) (d : Writ) : Moment :=
  let h := seen x d
  if silent .receipt h.request h.answer d.time then h.request.time
  else (h.answer.bind (·.what.received)).getD h.request.time

def stock (b : Book) (d : Writ) (x : Case) :=
  (account b x.a (point x d)).openAmount

def unpaidNow (b : Book) (d : Writ) (x : Case) :=
  (account b x.a d.time).openAmount

def between (b : Book) (a : Title) (t u : Moment) :=
  (rows b a u).filter fun e => t.earlier e.time

theorem timeOrder {b d x} (ok : Bound b d x) :
    x.h.request.time.through (point x d)=true ∧ (point x d).earlier d.time=true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,first⟩ := PartnerDeal.identity ok
  have base : x.h.request.time.through x.h.request.time=true := by simp [Moment.through]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sep,_,_,reply,_⟩ := ok.2.2.2.2
  simp only [point]
  split
  · exact ⟨base,first⟩
  cases ha : (seen x d).answer with
  | none => exact ⟨base,first⟩
  | some r =>
    simp only [Option.bind]
    cases hr : r.what.received with
    | none => exact ⟨base,first⟩
    | some u =>
      obtain ⟨_,_,_,_,_,_,sent,rec⟩ := (valid_iff ..).mp (reply r ha)
      have middle := rec _ hr
      have diff := sep r ha
      simp [PartnerDeal.separate,hr] at diff
      have last : u.through d.time=true := by
        cases h : x.h.answer with
        | none => simp [seen,visibleHistory,h,Option.filter] at ha
        | some e =>
          cases k : e.time.through d.time <;>
            simp [seen,visibleHistory,h,k,Option.filter] at ha
          subst r
          cases j : e.what.received with
          | none => simp [j] at hr
          | some v =>
            cases t : v.through d.time <;> simp [j,t,Option.filter] at hr
            exact hr ▸ t
      change x.h.request.time.earlier r.time=true at sent
      change x.h.request.time.through u=true ∧ u.earlier d.time=true
      constructor
      · simp only [Moment.through_iff,Moment.before_iff] at sent middle ⊢
        omega
      · simpa [Moment.through,diff.2] using last

theorem received {x : Case} {d : Writ} {r : Answer} {u t : Moment}
    (showing : (seen x d).answer=some r) (got : r.what.received=some u)
    (due : x.h.request.what.deadline=some t) (timely : u.through t=true)
    (prev : u.earlier d.time=true) :
    point x d=u ∧ window x d=r.what.refused := by
  have neg : silent .receipt (seen x d).request (seen x d).answer d.time=false := by
    change silent .receipt x.h.request _ _=false
    simp [silent,showing,date,got,due,timely,Option.any,Option.bind]
  rw [showing] at neg
  simp [point,window,schedule,neg,showing,Option.bind,got,denied,Option.any,prev]



theorem splitPaid (b : Book) (a : Title) (t u : Moment) (le : t.through u=true) :
    paid b a t + total (between b a t u) = paid b a u := by
  let f := fun e : Entry => (e.deal,e.what.forKey) == Offset.Register.Audit.Catalog.id a.b
  have aux (es : List Entry) :
      total ((es.filter fun e => e.time.through t).filter f) +
      total (((es.filter fun e => e.time.through u).filter f).filter
        fun e => t.earlier e.time) = total ((es.filter fun e => e.time.through u).filter f) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have h : e.time.through t=true ↔ e.time.through u=true ∧ t.earlier e.time=false := by
        rw [Bool.eq_false_iff]
        simp only [Ne,Moment.through_iff,Moment.before_iff] at le ⊢
        constructor <;> intro s <;> omega
      cases v : e.time.through t <;> cases w : e.time.through u <;>
        cases z : t.earlier e.time <;> simp [v,w,z] at h <;>
        cases k : f e <;> simp only [List.filter_cons,v,w,z,k,ite_true,Bool.false_eq_true,
          ite_false,total] <;> omega
  exact aux b.tape

theorem initial {b d x} (ok : Bound b d x) :
    opening b x d=(account b x.a x.h.request.time).openAmount := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,prev⟩ := PartnerDeal.identity ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,post⟩ := ok.2.2.2.2
  have sep (e : Entry) (h : e ∈ rows b x.a d.time) : e.time ≠ x.h.request.time := by
    have k := (post e h).2
    simp only [PartnerDeal.apart,Bool.and_eq_true,bne_iff_ne] at k
    exact k.1
  have eq (es : List Entry) (h : ∀ e ∈ es, e.time ≠ x.h.request.time) :
      total (es.filter fun e => e.time.earlier x.h.request.time) +
        total (es.filter fun e => x.h.request.time.earlier e.time) = total es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have ih' := ih fun a k => h a (List.Mem.tail _ k)
      have ne := h e (List.Mem.head _)
      have flip : e.time.earlier x.h.request.time=true ↔ x.h.request.time.earlier e.time=false := by
        rw [Bool.eq_false_iff]
        have g := (Moment.total e.time x.h.request.time).imp_right (fun p => p.resolve_left ne)
        simp only [Ne,Moment.before_iff] at g ⊢
        constructor <;> intro s <;> omega
      cases v : e.time.earlier x.h.request.time <;> cases w : x.h.request.time.earlier e.time <;>
        simp [v,w] at flip <;> simp [List.filter_cons,v,w,total] <;> omega
  have s := splitPaid b x.a x.h.request.time d.time (by simp [Moment.through,prev])
  have id := Nat.add_right_cancel ((eq _ sep).trans s.symm)
  unfold opening
  rw [id]
  rfl

theorem balances {b d x} (ok : Bound b d x) :
    opening b x d - total (between b x.a x.h.request.time (point x d)) = stock b d x ∧
    stock b d x - total (between b x.a (point x d) d.time) = unpaidNow b d x := by
  have m := timeOrder ok
  have a := splitPaid b x.a _ _ m.1
  have z := splitPaid b x.a (point x d) d.time (by simp [Moment.through,m.2])
  rw [initial ok]
  simp only [stock,unpaidNow,account,settle, Nat.sub_sub,a,z,and_self]

end Dogma.RefusedRemainder
