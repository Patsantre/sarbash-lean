import Dogma.MeansCalled
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Called
open Offset




def consult (w : Calendar) (v : View) (a : Docket) (t : Moment) : Option (List (Choice × Opinion)) :=
  (pre w a t).map fun n => (choices a).map fun c => (c,opinion v a t n c)

theorem consult_iff (w : Calendar) (v : View) (a : Docket) (t : Moment) (rows : List (Choice × Opinion)) :
    consult w v a t = some rows ↔
      ∃ n, Admission w a t n ∧ (choices a).map (fun c => (c,opinion v a t n c))=rows := by
  simp [consult,Option.map_eq_some',pre_iff]

theorem opinion_iff (w : Calendar) (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult w v a t=some rows)
    (c : Choice) (o : Opinion) :
    (c,o) ∈ rows ↔ Known a c ∧ ∃ n, Admission w a t n ∧ opinion v a t n c=o := by
  obtain ⟨n,h,rfl⟩ := (consult_iff ..).mp ok
  have single (m : Nat) : Admission w a t m ↔ n=m := by
    rw [←pre_iff,(pre_iff ..).mpr h,Option.some.injEq]
  simp [List.mem_map,choices_iff,single]
  constructor
  · rintro ⟨x,k,rfl,q⟩;exact ⟨k,q⟩
  · rintro ⟨k,q⟩;exact ⟨_,k,rfl,q⟩

theorem found_iff (w : Calendar) (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult w v a t=some rows)
    (c : Choice) (r : Result) :
    (c,.found r) ∈ rows ↔ Known a c ∧ c.path.owns=true ∧
      ∃ n s, Admission w a t n ∧ Quota.account v.quota v.law a t c.path=some s ∧ report v a t n c s=r := by
  rw [opinion_iff _ _ _ _ _ ok]
  cases j : Quota.account v.quota v.law a t c.path <;> cases f : c.path.owns <;>
    simp [opinion,j,f]

def Permitted (w : Calendar) (v : View) (a : Docket) (t : Moment) (c : Choice) (z : Nat) :=
  Known a c ∧ c.path.owns=true ∧ ∃ n s x k,
    Admission w a t n ∧
    Trace.Admissible (Register.through a.entries t) ∧
    Quota.Follows v.quota v.law a c.path {}
      (Register.through a.entries t) s ∧
    Course a.facts.principal.b.units n (Register.used s a.facts.principal.b.key) 0 x x ∧
    let m : Means := ⟨Quota.availableNow v.quota v.repeatRule v.law a.facts t s c.path,
       debit a.facts.principal.b a.bank t c.path.owns c.accessNow
         (Register.room s a.facts.principal),k⟩
    admissible m=true ∧ min a.relation.bound (access v.treatment x (union m))=z

theorem numeric (w : Calendar) (v : View) (a : Docket) (t : Moment) (c : Choice)
    (n : Nat) (s : Register.Ledger) (h : Admission w a t n)
    (j : Quota.account v.quota v.law a t c.path=some s) :
    n ≤ a.facts.principal.b.units ∧ Register.used s a.facts.principal.b.key ≤ a.facts.principal.b.units ∧
    Register.room s a.facts.principal + Register.used s a.facts.principal.b.key =
      a.facts.principal.b.units := by
  have k := amountBound h
  have e := (Quota.safeAccount _ _ _ _ _ _ j k.2).1
  exact ⟨k.1,e,Nat.sub_add_cancel e⟩

theorem correspondence (w : Calendar) (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult w v a t=some rows) (c : Choice) (z : Nat) :
    (∃ r, (c,.found r) ∈ rows ∧ r.maySeek.allows z=true) ↔ Permitted w v a t c z := by
  constructor
  · rintro ⟨r,l,q⟩
    obtain ⟨f,o,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ _ ok _ _).mp l
    obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ _ h j
    simp only [report] at q
    obtain ⟨x,k,b,g,y⟩ := (amounts_iff _ _ _ _ _ _ _ _ u d).mp q
    exact ⟨f,o,n,s,x,k,h,((Quota.account_iff ..).mp j).1,((Quota.account_iff ..).mp j).2,b,g,y⟩
  · rintro ⟨f,o,n,s,x,k,h,r,g,b,q⟩
    have j := (Quota.account_iff v.quota v.law a t c.path s).mpr ⟨r,g⟩
    obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ _ h j
    refine ⟨_,(found_iff w v a t rows ok c _).mpr ⟨f,o,n,s,h,j,rfl⟩,?_⟩
    simp only [report]
    exact (amounts_iff _ _ _ _ _ _ _ _ u d).mpr ⟨x,k,b,q⟩


theorem zeroOnly (w v a t rows) (ok : consult w v a t=some rows)
    (c r) (l : (c,.found r) ∈ rows)
    (enough : min r.refusedOrLate r.booked.principalLeft ≤ max r.canOffset r.canDebit)
    (z : Nat) (yes : r.maySeek.allows z=true) : z=0 := by
  obtain ⟨_,_,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ _ ok _ _).mp l
  obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ _ h j
  simp only [report,observed] at yes enough
  exact allCovered _ _ _ _ _ _ _ _ u d enough yes

theorem fixedRows (w v a t) (h : fixed a=true) :
    consult w v a t=Instant.consult v a t := by
  simp only [consult,Instant.consult,fixedCase w a t h]

end Dogma.Secondary.Means.Instant.Called
