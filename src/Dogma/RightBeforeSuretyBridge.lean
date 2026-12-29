import Dogma.RightBeforeSurety





set_option autoImplicit false

namespace Dogma.Personal.RightBeforeSurety
open Plea Promise

theorem unpaid (x) (h : Bargain.context x=true) : paid (current x)=0 := by
  simp only [Bargain.context,Bool.and_eq_true,and_assoc] at h
  have all := List.all_eq_true.mp h.2.2.2.2.1
  have disjoint (xs : List (Item Delivery))
      (es : ∀ e∈xs, (Bargain.goods x).direct e=true) :
      volume (Bargain.money x) x.record.atTime xs=0 := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have no : ¬ (Bargain.money x).direct e=true := fun a =>
        Sale.no_double_use x.record.terms e ⟨es e (by simp),a⟩
      rw [volume,if_neg (fun g => no g.2),ih (fun i k => es i (List.mem_cons_of_mem _ k))]
  exact disjoint _ (fun e m => ((Bool.and_eq_true ..).mp (all e m)).1)

theorem same_value (x) (h : Bargain.context x=true) :
    accepted (current x)=Bargain.earned x := by
  have bound := (Bargain.contents _ h).2.2.2.2
  change Bargain.delivered x * (if x.quantity=1 then x.record.terms.price else 1) = _
  by_cases k : Bargain.delivered x=0
  · simp [Bargain.earned,k]
  by_cases u : x.quantity=1
  · have one : Bargain.delivered x=1 := by omega
    simp [Bargain.earned,one,u]
  simp [Bargain.earned,k,u]

theorem ordinary_iff (x n) (ok : Facts (current x)) (h : Bargain.context x=true)
    (pos : 0<n) : Ground (current x) n ↔ n ≤ Bargain.earned x := by
  have bornNow : born (current x)=true := ok.1.2.2.2.2.2.1
  have no : ¬ Prevented (current x) := fun a => by cases a.1.2.1
  have clear : ¬ Opposed (current x) := by simp [Opposed,current]
  have bound : Bargain.earned x ≤ price (current x) :=
    of_decide_eq_true ((Bool.and_eq_true ..).mp h).2
  have past : (current x).sale.dueDay < (current x).cut.day := by
    simp only [Bargain.context,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
    exact h.2.2.2.1
  rw [← supported_iff,inspect_iff]
  simp [Reading,Ready,ok,bornNow,unpaid _ h,same_value _ h,no,clear,pos,past]
  omega



theorem within_portion (f c n) (g : Ground f n)
    (w : Within c (Bargain.apparent f.sale) f.cut) :
    Within c (portion f n) f.cut := by
  have stamp := (default_iff f n f.cut).mpr ⟨g,rfl⟩
  obtain ⟨_,bornNow,_,_,_,_,p,_,_,_,le,_⟩ := g
  obtain ⟨form,sel,sigAt,_,eff,_,alive,component,_,d,k,scope⟩ := w
  have small : n ≤ price f := by omega
  have inc : included c.guaranty c.words c.catalogue c.agreements c.signed
      (portion f n).file=true := by
    cases e : c.words <;> rw [e] at sel <;> exact sel
  exact ⟨form,inc,sigAt,⟨_,stamp,bornNow,by simp [Moment.through]⟩,
    eff,rfl,alive,component,fun _ => ⟨rfl,rfl,small⟩,d,k,scope⟩

theorem apparent_bound (f c n q d) (pos : 0<n)
    (raw : recover c (Bargain.apparent f.sale) f.cut=some d)
    (sep : separate f c) :
    claim f c n=some q ↔ Ground f n ∧ n ≤ d.qty ∧ q=address f c n := by
  obtain ⟨w,_,rfl⟩ := (recover_iff ..).mp raw
  rw [claim_iff]
  have bound (g : Ground f n) :
      Room c n ↔ n ≤ amount (prepare c (Bargain.apparent f.sale) f.cut)
        (Bargain.apparent f.sale).due := by
    obtain ⟨_,_,_,_,_,_,p,_,_,_,le,_⟩ := g
    have small : n ≤ (Bargain.apparent f.sale).due :=
      show n ≤ price f from by omega
    cases e : c.guaranty.totalPaymentLimit <;>
      simp only [Room,amount,prepare,e,Option.map,Option.getD] <;> simp <;> omega
  exact ⟨fun ⟨g,_,_,lim,a⟩ => ⟨g,(bound g).mp lim,a⟩,
    fun ⟨g,u,a⟩ => ⟨g,sep,(coverage_iff f c n g).mp (within_portion f c n g w),(bound g).mpr u,a⟩⟩



theorem previous_iff (x c w s a r n q) (ok : Facts (current x)) (pos : 0<n)
    (old : Bargain.submit x c .combined w s a=some r) :
    claim (current x) c n=some q ↔
      n ≤ r.left ∧ n ≤ Bargain.earned x ∧ q=address (current x) c n := by
  obtain ⟨d,raw,held,h,route,i,j,rfl⟩ := (Bargain.caseFile ..).mp old
  have ident : d.instrument=c.guaranty.id := by
    rw [((recover_iff ..).mp raw).2.2]
  rw [ident] at i j
  have sep : separate (current x) c := ⟨route,i,j⟩
  rw [apparent_bound (current x) c n q d pos raw sep,ordinary_iff x n ok h pos]
  have ex : x.exempt=false := ok.2.2.2.1
  rw [Catalogue.restored,Bargain.reduced x h,if_neg (by simp [ex])] at held
  have bound : Bargain.earned x ≤ x.record.terms.price :=
    of_decide_eq_true ((Bool.and_eq_true ..).mp h).2
  simp only [Nat.le_min]
  constructor
  · rintro ⟨e,k,u⟩
    exact ⟨⟨k,by omega⟩,e,u⟩
  exact fun ⟨⟨k,_⟩,e,u⟩ => ⟨e,k,u⟩

theorem full_iff (x c w s r n q) (ok : Facts (current x)) (pos : 0<n)
    (old : Bargain.submit x c .combined w s (Bargain.protection x)=some r) :
    claim (current x) c n=some q ↔ n ≤ r.left ∧ q=address (current x) c n := by
  obtain ⟨d,_,_,_,left⟩ := Bargain.inFull _ _ _ _ _ old ok.2.2.2.1
  rw [previous_iff x c w s (Bargain.protection x) r n q ok pos old]
  exact ⟨fun ⟨k,_,u⟩ => ⟨k,u⟩,fun ⟨k,u⟩ => ⟨k,by omega,u⟩⟩

end Dogma.Personal.RightBeforeSurety
