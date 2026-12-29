import Dogma.MeansOpinion
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Secondary.Means.Instant
open Offset

def Permitted (v : View) (a : Docket) (t : Moment) (c : Choice) (z : Nat) :=
  Known a c ∧ c.path.owns=true ∧ ∃ n s x k,
    HearingAt a t n ∧
    Trace.Admissible (Register.through a.entries t) ∧
    Quota.Follows v.quota v.law a c.path {}
      (Register.through a.entries t) s ∧
    Course a.facts.principal.b.units n (Register.used s a.facts.principal.b.key) 0 x x ∧
    let m : Means := ⟨Quota.availableNow v.quota v.repeatRule v.law a.facts t s c.path,
       debit a.facts.principal.b a.bank t c.path.owns c.accessNow
         (Register.room s a.facts.principal),k⟩
    admissible m=true ∧ min a.relation.bound (access v.treatment x (union m))=z

theorem numeric (v : View) (a : Docket) (t : Moment) (c : Choice)
    (n : Nat) (s : Register.Ledger) (h : HearingAt a t n)
    (j : Quota.account v.quota v.law a t c.path=some s) :
    n ≤ a.facts.principal.b.units ∧ Register.used s a.facts.principal.b.key ≤ a.facts.principal.b.units ∧
    Register.room s a.facts.principal + Register.used s a.facts.principal.b.key =
      a.facts.principal.b.units := by
  have k := eligible a t n h
  have e := (Quota.safeAccount _ _ _ _ _ _ j k.2).1
  exact ⟨k.1,e,Nat.sub_add_cancel e⟩

theorem correspondence (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows) (c : Choice) (z : Nat) :
    (∃ r, (c,.found r) ∈ rows ∧ r.maySeek.allows z=true) ↔ Permitted v a t c z := by
  constructor
  · rintro ⟨r,l,q⟩
    obtain ⟨f,o,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
    obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ h j
    simp only [report] at q
    obtain ⟨x,k,b,g,y⟩ := (amounts_iff _ _ _ _ _ _ _ _ u d).mp q
    exact ⟨f,o,n,s,x,k,h,((Quota.account_iff ..).mp j).1,((Quota.account_iff ..).mp j).2,b,g,y⟩
  · rintro ⟨f,o,n,s,x,k,h,r,g,b,q⟩
    have j := (Quota.account_iff v.quota v.law a t c.path s).mpr ⟨r,g⟩
    obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ h j
    refine ⟨_,(found_iff v a t rows ok c _).mpr ⟨f,o,n,s,h,j,rfl⟩,?_⟩
    simp only [report]
    exact (amounts_iff _ _ _ _ _ _ _ _ u d).mpr ⟨x,k,b,q⟩

theorem capped (r : Repeat) (p : Rule) (d : Facts) (t : Moment)
    (s : Register.Ledger) (w : World) :
    maxNet r p d t s w ≤ Register.room s d.principal ∧
    maxNet r p d t s w ≤ Register.room s d.opposite := by
  have l : ceiling p d t s w ≤ Register.room s d.opposite ∧
      ceiling p d t s w ≤ Register.room s d.principal := Nat.le_min.mp (bounded ..)
  cases r <;> simp only [maxNet,total] <;> (try split) <;> omega

theorem intact (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows) :
    r.booked.principalLeft + (r.booked.cash+r.booked.net) = a.facts.principal.b.units ∧
    r.canOffset ≤ r.booked.principalLeft ∧ r.canOffset ≤ r.booked.oppositeLeft ∧
    r.canDebit ≤ r.booked.principalLeft ∧
    ∀ z, r.maySeek.allows z=true → z ≤ r.booked.principalLeft ∧
      z ≤ r.refusedOrLate ∧ z ≤ a.relation.bound := by
  obtain ⟨_,_,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
  obtain ⟨u,d,e⟩ := numeric _ _ _ _ _ _ h j
  simp only [report,observed]
  have m := capped v.repeatRule v.law a.facts t s c.path
  have b := (Quota.left_iff v.quota a.facts s c.path
    (maxNet v.repeatRule v.law a.facts t s c.path) _).mp (Nat.le_refl _)
  refine ⟨e,Nat.le_trans b.1 m.1,Nat.le_trans b.1 m.2,stillCounts _ _ _ _ _ _ _ (Nat.le_refl _),?_⟩
  intro z q
  have w := notSpent _ _ _ _ _ _ _ _ u d q
  exact ⟨by omega,w.2⟩

theorem barrier (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows)
    (enough : min r.refusedOrLate r.booked.principalLeft ≤ max r.canOffset r.canDebit)
    (z : Nat) (q : r.maySeek.allows z=true) : z=0 := by
  obtain ⟨_,_,n,s,h,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
  obtain ⟨u,d,_⟩ := numeric _ _ _ _ _ _ h j
  simp only [report,observed] at q enough
  exact allCovered _ _ _ _ _ _ _ _ u d enough q

theorem emptyAccount (v : View) (a : Docket) (t : Moment)
    (rows : List (Choice × Opinion)) (ok : consult v a t=some rows)
    (c : Choice) (r : Result) (l : (c,.found r) ∈ rows)
    (i : Instruction) (empty : emptyAttempt a.facts.principal.b a.bank t r.booked.principalLeft i=true)
    (noOther : r.canOffset=0) (notPaid : r.booked.cash+r.booked.net=0) (z : Nat) :
    r.maySeek.allows z=true ↔ min a.relation.bound r.refusedOrLate=z := by
  obtain ⟨_,_,n,s,h,_,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp l
  have k := (noDebit _ _ _ _ _ empty c.path.owns c.accessNow).1
  simp only [report,observed] at k notPaid noOther ⊢
  rw [k,noOther,Register.used,notPaid]
  exact noMeans _ _ _ _ _ (eligible _ _ _ h).1
end Dogma.Secondary.Means.Instant
