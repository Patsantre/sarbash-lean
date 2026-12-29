import Dogma.ReplaceJoined



set_option autoImplicit false
namespace Dogma.Injury.Replace.Other.Together.Tape

def shipments (f : File) (xs : Deliveries) := xs.filter f.contract.duty.direct
def cash (f : File) (e : Item Delivery) :=
  (price f ⟨0,0,0,0,none⟩).direct e || (Redress.newDuty f.incident f.loss).direct e
def payments (f : File) (xs : Deliveries) := xs.filter (cash f)
def loaded (f : File) (xs : Deliveries) := {f with paid:=payments f xs}

def run (v) (f : File) (xs : Deliveries) (r qs a) :=
  if Trace.ordered xs && f.paid.isEmpty then review v (loaded f xs) (shipments f xs) r qs a else []

theorem input (v f xs r qs a x) : x ∈ run v f xs r qs a ↔
    Trace.Admissible xs ∧ f.paid=[] ∧ x ∈ review v (loaded f xs) (shipments f xs) r qs a := by
  have empty (ys : Deliveries) : ys.isEmpty=true ↔ ys=[] := by cases ys <;> simp [List.isEmpty]
  rw [run,Price.on]
  simp only [Trace.ordered_iff,Bool.and_eq_true,empty,and_assoc]

theorem route (f xs e z) :
    (e ∈ shipments f xs ↔ e ∈ xs ∧ Qualifies f.contract.duty e) ∧
    (e ∈ payments f xs ↔ e ∈ xs ∧
      (Qualifies (price f z) e ∨ Qualifies (Redress.newDuty f.incident f.loss) e)) := by
  simp only [shipments,payments,List.mem_filter,cash,Bool.or_eq_true,←direct_iff]
  exact ⟨True.intro,Iff.rfl⟩

theorem preserve (b : Bond) (t : Moment) (xs : Deliveries)
    (g : Item Delivery → Bool) (h : ∀ e, b.direct e=true → g e=true) :
    volume b t (xs.filter g)=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases k : g x=true
    · simp [List.filter,k,volume,ih]
    have q : b.direct x≠true := fun e => k (h x e)
    simp [List.filter,k,volume,q,ih]

theorem exactVolume (f xs z t) :
    volume f.contract.duty t (shipments f xs)=volume f.contract.duty t xs ∧
    volume (price f z) t (payments f xs)=volume (price f z) t xs ∧
    volume (Redress.newDuty f.incident f.loss) t (payments f xs)=
      volume (Redress.newDuty f.incident f.loss) t xs := by
  refine ⟨preserve _ _ _ _ (fun _ h => h),preserve _ _ _ _ ?_,preserve _ _ _ _ ?_⟩
  · exact fun e h => (Bool.or_eq_true ..).mpr (Or.inl h)
  · exact fun e h => (Bool.or_eq_true ..).mpr (Or.inr h)

theorem trueBalance (v f xs r qs a i n b) (h : (i,n,b) ∈ run v f xs r qs a) :
    let z := bill f (shipments f xs) i n
    b.difference.openAmount=n-volume (price f z) f.seen xs ∧
    b.more.openAmount=f.loss.units-volume (Redress.newDuty f.incident f.loss) f.seen xs := by
  have j := ((input ..).mp h).2.2
  obtain ⟨_,_,_,p,q,ip,iq,h1,h2,_⟩ := conservation _ _ _ _ _ _ _ _ _ j
  let z := bill f (shipments f xs) i n
  have e1 : volume (price f z) f.seen (payments f xs)=p := (received_iff ..).mpr ip
  have e2 : volume (Redress.newDuty f.incident f.loss) f.seen (payments f xs)=q :=
    (received_iff ..).mpr iq
  obtain ⟨_,g,k⟩ := exactVolume f xs z f.seen
  rw [g] at e1
  rw [k] at e2
  change b.difference.openAmount=n-volume (price f z) f.seen xs ∧ _
  rw [e1,e2]
  exact ⟨h1,h2⟩
end Dogma.Injury.Replace.Other.Together.Tape
