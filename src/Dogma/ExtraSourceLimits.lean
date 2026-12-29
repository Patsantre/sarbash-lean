import Dogma.ExtraSourceReview
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Several.ExtraSource
open Offset

def Unique (v : Means.Reading) (i : Input) (z : Nat) :=
  ∀ q, possible v i q=some true ↔ q=z

theorem hit (v : Means.Reading) (i : Input) (z : Nat) :
    possible v i z=some true ↔ Complete v i ∧ ∃ r ∈ results v i, r.limits.allows z=true := by
  cases h : clear v i <;> simp [possible,h,←clear_iff,List.any_eq_true]

theorem positive {v : Means.Reading} {i : Input} {xs : Sheet} {n : Nat} {s : Register.Ledger}
    (b : Branch v i xs n s) : 0<i.file.demand.what.amount :=
  b.2.2.verified.link.2.2.2.2.2.2.1

theorem threshold {v : Means.Reading} {i : Input} {e : Evidence}
    (ok : ask v i=some e) (a : Bool) :
    e.allows a=true ↔ ∃ z, possible v i z=some true ∧ answerAt i.file.demand.what.amount z=a := by
  unfold ask at ok
  split at ok
  · rename_i c
    cases ok
    rw [Evidence.conclude_iff]
    simp only [hit,(clear_iff ..).mp c,true_and]
    constructor
    · rintro ⟨z,k,u⟩
      obtain ⟨r,m,h⟩ := Joint.collect.mp k
      obtain ⟨l,p,q⟩ := (ends_iff ..).mp ⟨z,h,u⟩
      exact ⟨l,⟨r,m,p⟩,q⟩
    · rintro ⟨z,⟨r,m,h⟩,u⟩
      obtain ⟨l,p,q⟩ := (ends_iff ..).mpr ⟨z,h,u⟩
      exact ⟨l,Joint.collect.mpr ⟨r,m,p⟩,q⟩
  · cases ok

theorem uniqueAnswer {v : Means.Reading} {i : Input} {z : Nat} (h : Unique v i z) :
    ask v i=some (definite (answerAt i.file.demand.what.amount z)) := by
  cases k : ask v i with
  | none => exact ((gap_iff ..).mp k ((hit ..).mp ((h z).mpr rfl)).1).elim
  | some e =>
    have same (a : Bool) : e.allows a=true ↔ answerAt i.file.demand.what.amount z=a := by
      rw [threshold k]
      unfold Unique at h
      simp [h]
    have t := same true
    have f := same false
    cases p : answerAt i.file.demand.what.amount z <;> rw [p] at t f <;>
      cases e <;> simp [Evidence.allows,definite,Evidence.ofOption] at t f ⊢



def edge (v : Means.Reading) (i : Input) (r : Outcome) (x : Nat) :=
  min i.file.docket.relation.bound (access v x r.available)

def low (v : Means.Reading) (i : Input) (r : Outcome) := edge v i r r.unpaidPart.lo
def high (v : Means.Reading) (i : Input) (r : Outcome) := edge v i r r.unpaidPart.hi

theorem monotone (v : Means.Reading) (x y m : Nat) (h : x ≤ y) :
    access v x m ≤ access v y m := by
  cases v <;> simp only [access] <;> repeat' first | omega | split

theorem edges {v : Means.Reading} {i : Input} {r : Outcome} (m : r ∈ results v i) :
    r.limits.allows (low v i r)=true ∧ r.limits.allows (high v i r)=true ∧
    ∀ z, r.limits.allows z=true → low v i r ≤ z ∧ z ≤ high v i r := by
  obtain ⟨xs,n,s,b,rfl⟩ := (results_iff ..).mp m
  have k := bounds b.2.2
  obtain ⟨l,h⟩ := live _ _ _ 0 k.1 k.2
  refine ⟨(Several.limits_iff v b.2.2 _).mpr ⟨_,l,rfl⟩,
    (Several.limits_iff v b.2.2 _).mpr ⟨_,h,rfl⟩,?_⟩
  intro z ok
  obtain ⟨x,t,rfl⟩ := (Several.limits_iff v b.2.2 z).mp ok
  have a := (unpaid_iff _ _ _ _ k.1 k.2).mpr t
  have cap (k u w : Nat) (le : u ≤ w) : min k u ≤ min k w := by omega
  exact ⟨cap _ _ _ (monotone v _ _ _ a.1),cap _ _ _ (monotone v _ _ _ a.2)⟩



theorem spread_iff (v : Means.Reading) (i : Input) :
    (∃ x y, possible v i x=some true ∧ possible v i y=some true ∧ x<y) ↔
    Complete v i ∧ ∃ r ∈ results v i, ∃ q ∈ results v i, low v i r < high v i q := by
  simp only [hit]
  constructor
  · rintro ⟨x,y,⟨c,r,m,a⟩,⟨_,q,k,b⟩,l⟩
    exact ⟨c,r,m,q,k,Nat.lt_of_le_of_lt ((edges m).2.2 x a).1
      (Nat.lt_of_lt_of_le l ((edges k).2.2 y b).2)⟩
  · rintro ⟨c,r,m,q,k,l⟩
    exact ⟨_,_,⟨c,r,m,(edges m).1⟩,⟨c,q,k,(edges k).2.1⟩,l⟩

theorem uncertain_iff (v : Means.Reading) (i : Input) :
    ask v i=some .unknown ↔ Complete v i ∧
      (∃ r ∈ results v i, low v i r < i.file.demand.what.amount) ∧
      (∃ q ∈ results v i, i.file.demand.what.amount ≤ high v i q) := by
  cases k : ask v i with
  | none => simp [(gap_iff ..).mp k]
  | some e =>
    have both : e=.unknown ↔ e.allows false=true ∧ e.allows true=true := by
      cases e <;> decide
    rw [Option.some.injEq,both,threshold k,threshold k]
    simp only [hit,answerAt,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le]
    constructor
    · rintro ⟨⟨x,⟨c,r,m,a⟩,l⟩,y,⟨_,q,u,b⟩,h⟩
      exact ⟨c,⟨r,m,Nat.lt_of_le_of_lt ((edges m).2.2 x a).1 l⟩,
        ⟨q,u,Nat.le_trans h ((edges u).2.2 y b).2⟩⟩
    · rintro ⟨c,⟨r,m,l⟩,q,u,h⟩
      exact ⟨⟨_,⟨c,r,m,(edges m).1⟩,l⟩,_,⟨c,q,u,(edges u).2.1⟩,h⟩



theorem branch_reading (v w : Means.Reading) (i : Input) (xs : Sheet) (n : Nat)
    (s : Register.Ledger) : Branch v i xs n s ↔ Branch w i xs n s := by
  simp only [Branch]
  cases i.failure <;> rfl

theorem complete_reading (v w : Means.Reading) (i : Input) :
    Complete v i ↔ Complete w i := by
  simp only [Complete,branch_reading v w]

def Live (i : Input) :=
  Complete .uncovered i ∧ ∃ xs n s, Branch .uncovered i xs n s

theorem unique_iff (v : Means.Reading) (i : Input) (z : Nat) :
    Unique v i z ↔ Live i ∧
      ∀ xs n s, Branch .uncovered i xs n s →
        ∀ q, (output v (applySheet i.file xs) n s).limits.allows q=true → q=z := by
  constructor
  · intro k
    obtain ⟨c,r,m,_⟩ := (hit ..).mp ((k z).mpr rfl)
    obtain ⟨xs,n,s,b,_⟩ := (results_iff ..).mp m
    refine ⟨⟨(complete_reading ..).mp c,xs,n,s,(branch_reading ..).mp b⟩,?_⟩
    intro ys u t a q h
    exact (k q).mp ((hit ..).mpr
      ⟨c,_,(results_iff ..).mpr ⟨ys,u,t,(branch_reading ..).mp a,rfl⟩,h⟩)
  · rintro ⟨⟨c,xs,n,s,b⟩,only⟩ q
    rw [hit]
    constructor
    · rintro ⟨_,r,m,h⟩
      obtain ⟨ys,u,t,a,rfl⟩ := (results_iff ..).mp m
      exact only ys u t ((branch_reading ..).mp a) q h
    · rintro rfl
      have m := (results_iff v i _).mpr ⟨xs,n,s,(branch_reading ..).mp b,rfl⟩
      have h := (edges m).1
      rw [only xs n s b _ h] at h
      exact ⟨(complete_reading ..).mp c,_,m,h⟩

theorem blocked_iff (i : Input) :
    (∀ v, Unique v i 0) ↔ Live i ∧
      ∀ xs n s, Branch .uncovered i xs n s →
        let f := applySheet i.file xs
        Plan f s (min n (Register.room s f.main)) := by
  simp only [unique_iff]
  constructor
  · intro h
    exact ⟨(h .uncovered).1,fun xs n s b =>
      (Several.blocked_iff b.2.2).mp (fun v => (h v).2 xs n s b)⟩
  · rintro ⟨l,h⟩ v
    exact ⟨l,fun xs n s b => (Several.blocked_iff b.2.2).mpr (h xs n s b) v⟩

theorem noPostings {i : Input} {v : Means.Reading} {xs : Sheet}
    {n : Nat} {s : Register.Ledger} (b : Branch v i xs n s)
    (e : i.file.docket.entries=[]) : s={} := by
  have h := (ledger_iff _ b.2.2.verified _).mpr b.2.2.posted
  have k : (applySheet i.file xs).docket.entries=[] := e
  rw [File.ledger,k] at h
  exact Option.some.inj h.symm



theorem oneSource {i : Input} (l : Live i) (w : Way) (m : w ∈ i.file.roster)
    (known : Fixed w) (full : ∀ xs n s, Branch .uncovered i xs n s →
      Usable i.file s w (Register.room s i.file.main)) :
    ∀ v, Unique v i 0 := by
  rw [blocked_iff]
  refine ⟨l,?_⟩
  intro xs n s b
  let f := applySheet i.file xs
  have k := (versions_iff ..).mpr (selected l.1.1 b.1 w m)
  rw [fixedVersions _ known] at k
  have a : pick xs w=w := by simpa using k
  obtain ⟨r,t⟩ := roster_eq l.1.1 b.1
  have present : w ∈ f.roster := by
    rw [r]
    exact List.mem_map.mpr ⟨_,m,a⟩
  have same : capacity f s w=capacity i.file s w := by
    cases w with
    | net => rfl
    | bank => simp only [capacity,show f.main=i.file.main from t]; rfl
  have le := included b.2.2 w present
  rw [same] at le
  rw [plan_iff,maximum,t]
  exact Nat.le_min.mpr ⟨Nat.min_le_right ..,Nat.le_trans (Nat.min_le_right ..)
    (Nat.le_trans ((usable_iff ..).mp (full xs n s b)) le)⟩

theorem fullBeforePayment {i : Input} (l : Live i) (e : i.file.docket.entries=[])
    (w : Way) (m : w ∈ i.file.roster) (k : Fixed w)
    (full : Usable i.file {} w i.file.main.b.units) (v : Means.Reading) :
    Unique v i 0 ∧ ask v i=some .no := by
  have u := oneSource l w m k (fun _ _ _ b => by rw [noPostings b e]; exact full) v
  obtain ⟨_,_,_,b⟩ := l.2
  exact ⟨u,by rw [uniqueAnswer u]; simp [answerAt, Nat.ne_of_gt (positive b)]; rfl⟩

def Empty : Way → Prop
  | .bank a => a.funds.amount=0
  | .net d => d.otherRight=.no

theorem emptyCapacity (f : File) (s : Register.Ledger) {w u : Way}
    (a : Empty w) (h : Supported w u) : capacity f s u=0 := by
  cases w with
  | bank b =>
    obtain ⟨_,_,rfl⟩ := h
    change b.funds.amount=0 at a
    simp [capacity,debit,refineBank,a]
  | net d =>
    obtain ⟨p,k,rfl⟩ := h
    have z := k.2.1
    change d.otherRight=.no at a
    have x : p.counter=false := by simpa [a,Evidence.allows] using z
    simp [capacity,ceiling,openAt,Hearing.threshold,version,refineNet,x,definite,Evidence.ofOption]

theorem emptyMaximum {i : Input} {v : Means.Reading} {xs : Sheet}
    {n : Nat} {s : Register.Ledger} (p : Prepared i.file) (b : Branch v i xs n s)
    (noneLeft : ∀ w ∈ i.file.roster, Empty w) :
    maximum (applySheet i.file xs) s=0 := by
  let f := applySheet i.file xs
  have all (u : Way) (a : u ∈ f.inventory.ways) : capacity f s u=0 := by
    have m := b.2.2.verified.roster.complete _ a
    rw [(roster_eq p b.1).1] at m
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp m
    exact emptyCapacity f s (noneLeft w k) (selected p b.1 _ k)
  have zero (ws : List Way) (h : ∀ u ∈ ws, capacity f s u=0) :
      sumBy (capacity f s) ws=0 := by
    induction ws with
    | nil => rfl
    | cons a as ih =>
      rw [sumBy,h _ (by simp),ih (fun w m => h w (by simp [m]))]
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.min_le_right ..)
    (Nat.le_trans (sumBound f s f.inventory.pools) (Nat.le_of_eq (zero _ all))))

theorem sameHearing {i : Input} {xs : Sheet} (p : Prepared i.file) (h : Compatible i xs) :
    hear (applySheet i.file xs).docket i.file.time=hear i.file.docket i.file.time := by
  obtain ⟨w,_,e⟩ := selected p h (.net i.file.docket.facts) (by simp [File.roster])
  obtain ⟨b,_,k⟩ := selected p h (.bank i.file.docket.bank) (by simp [File.roster])
  simp only [applySheet,e,k]
  rfl




theorem emptyBeforePayment {i : Input} (l : Live i) (e : i.file.docket.entries=[])
    (noneLeft : ∀ w ∈ i.file.roster, Empty w) (n : Nat)
    (heard : hear i.file.docket i.file.time=some n) (v : Means.Reading) :
    Unique v i (min i.file.docket.relation.bound n) := by
  rw [unique_iff]
  refine ⟨l,?_⟩
  intro xs k s b q ok
  have h := (hear_iff ..).mpr b.2.2.heard
  change hear (applySheet i.file xs).docket i.file.time=some k at h
  rw [sameHearing l.1.1 b.1,heard] at h
  cases h
  have paid : used (applySheet i.file xs) s=0 := by rw [noPostings b e]; rfl
  have a := (bounds b.2.2).1
  simp only [output,paid,emptyMaximum l.1.1 b noneLeft] at ok
  exact ((Means.Instant.noMeans _ _ _ _ _ a).mp ok).symm

theorem live_iff (v : Means.Reading) (i : Input) :
    Live i ↔ ∃ e, ask v i=some e ∧ e≠.conflict := by
  constructor
  · rintro ⟨c,xs,n,s,b⟩
    cases h : ask v i with
    | none => exact ((gap_iff ..).mp h ((complete_reading ..).mp c)).elim
    | some e =>
      refine ⟨e,rfl,?_⟩
      intro k
      subst e
      exact disjoint b.2.2 (((conflict_iff ..).mp h).2 xs b.1)
  · rintro ⟨e,h,d⟩
    have c : Complete v i := by
      rw [←clear_iff]
      unfold ask at h
      split at h
      · assumption
      · cases h
    have opt : ∃ a, e.allows a=true := by cases e <;> first | contradiction | decide
    obtain ⟨a,k⟩ := opt
    obtain ⟨xs,n,s,b⟩ := (existsAnswer ..).mp ⟨a,(answers h a).mp k⟩
    exact ⟨(complete_reading ..).mp c,xs,n,s,(branch_reading ..).mp b⟩




theorem separateSheets {v : Means.Reading} {i : Input}
    (flat : ∀ r ∈ results v i, low v i r=high v i r)
    (spread : ∃ x y, possible v i x=some true ∧ possible v i y=some true ∧ x<y) :
    ∃ xs ys r q, (xs,.found r) ∈ rows v i ∧ (ys,.found q) ∈ rows v i ∧
      xs≠ys ∧ low v i r < low v i q := by
  obtain ⟨_,r,m,q,h,k⟩ := (spread_iff ..).mp spread
  rw [←flat q h] at k
  obtain ⟨xs,n,s,b,f⟩ := (results_iff ..).mp m
  obtain ⟨ys,u,t,a,g⟩ := (results_iff ..).mp h
  have first := (found_iff v i xs r).mpr ⟨n,s,b,f⟩
  have second := (found_iff v i ys q).mpr ⟨u,t,a,g⟩
  refine ⟨xs,ys,r,q,first,second,?_,k⟩
  rintro rfl
  have eq := ((row_iff ..).mp first).2.symm.trans ((row_iff ..).mp second).2
  cases eq
  exact Nat.lt_irrefl _ k

end Dogma.Secondary.Means.Instant.Several.ExtraSource
