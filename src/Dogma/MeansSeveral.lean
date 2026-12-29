import Dogma.MeansSeveralPlans
import Dogma.SecondaryTried
set_option autoImplicit false

namespace Dogma.Secondary.Means.Instant.Several
open Offset



structure Basis (f : File) (n : Nat) (s : Register.Ledger) : Prop where
  verified : Verified f
  heard : HearingAt f.docket f.time n
  posted : Posted f s
  coherent : Coherent f s

def used (f : File) (s : Register.Ledger) := Register.used s f.main.b.key

def Remaining (f : File) (n : Nat) (s : Register.Ledger) (x : Nat) :=
  Course f.main.b.units n (used f s) 0 x x

theorem bounds {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s) :
    n ≤ f.main.b.units ∧ used f s ≤ f.main.b.units := by
  have q := (conservation f b.verified s b.posted).1
  exact ⟨(eligible _ _ _ b.heard).1, Nat.le.intro (by rw [Nat.add_comm]; exact q)⟩



theorem firstStep {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s)
    (z : Nat) (pos : 0<z) :
    let h := f.inventory.history
    z ≤ n ↔ z ≤ h.request.what.amount ∧
      ((∃ last, h.request.what.deadline=some last ∧ last.earlier f.time=true ∧
         ¬∃ r t, h.answer=some r ∧ r.what.received=some t ∧ t.through last=true) ∨
       (∃ r t, h.answer=some r ∧ r.what.received=some t ∧ t.earlier f.time=true ∧
         z ≤ r.what.refused)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,validReply,eq⟩ := b.heard
  rw [b.verified.first,←eq]
  let h := visibleHistory f.docket.history f.time
  have limit : schedule .receipt h f.time ≤ h.request.what.amount := by
    unfold schedule
    split
    · exact Nat.le_refl _
    cases k : h.answer with
    | none => exact Nat.zero_le _
    | some r =>
      have e := ((valid_iff ..).mp (validReply r k)).2.2.2.2.2.1
      simp only [denied]
      split
      · exact e
      · exact Nat.zero_le _
  constructor
  · intro le
    have q := Nat.le_trans le limit
    exact ⟨q,(schedule_iff .receipt h f.time z q pos).mp le⟩
  · rintro ⟨q,x⟩
    exact (schedule_iff .receipt h f.time z q pos).mpr x



theorem fixedForm (v : Means.Reading) (o n u m limit z : Nat) (d : n ≤ o) (p : u ≤ o) :
    (amounts v o n u m 0 limit).allows z=true ↔
      ∃ x, Course o n u 0 x x ∧ min limit (access v x m)=z := by
  rw [amounts_iff _ _ _ _ _ _ _ _ d p]
  constructor
  · rintro ⟨x,k,c,g,e⟩
    have k0 : k=0 := Nat.eq_zero_of_le_zero (of_decide_eq_true g).2
    exact ⟨x,c,by simpa [union,k0] using e⟩
  · rintro ⟨x,c,e⟩
    exact ⟨x,0,c,by simp [admissible],by simpa [union] using e⟩

structure Outcome where
  cash : Nat
  net : Nat
  left : Nat
  gate : Nat
  unpaidPart : Range
  available : Nat
  limits : Form
  deriving DecidableEq, Repr

def output (v : Means.Reading) (f : File) (n : Nat) (s : Register.Ledger) : Outcome :=
  let k := f.main.b.key
  let o := f.main.b.units
  let m := maximum f s
  ⟨s.money k,s.offset k,Register.room s f.main,n,unpaid o n (used f s),m,
    amounts v o n (used f s) m 0 f.docket.relation.bound⟩



def run (v : Means.Reading) (f : File) : Option Outcome := do
  if check f then
    let n ← hear f.docket f.time
    let s ← f.ledger
    if budgets f s then some (output v f n s) else none
  else none

theorem run_iff (v : Means.Reading) (f : File) (r : Outcome) :
    run v f=some r ↔ ∃ n s, Basis f n s ∧ output v f n s=r := by
  unfold run
  cases h : check f with
  | false =>
    constructor
    · intro k; cases k
    · rintro ⟨_,_,b,_⟩
      exact (Bool.false_ne_true (h.symm.trans ((check_iff _).mpr b.verified))).elim
  | true =>
    have a := (check_iff _).mp h
    simp only [if_true,bind,Option.bind_eq_some,hear_iff,ledger_iff f a]
    constructor
    · rintro ⟨n,g,s,j,t⟩
      split at t
      · rename_i ok
        exact ⟨n,s,⟨a,g,j,(budgets_iff ..).mp ok⟩,Option.some.inj t⟩
      · cases t
    · rintro ⟨n,s,b,rfl⟩
      exact ⟨n,b.heard,s,b.posted,by rw [if_pos ((budgets_iff ..).mpr b.coherent)]⟩

theorem missing_iff (v : Means.Reading) (f : File) :
    run v f=none ↔ ¬∃ n s, Basis f n s := by
  constructor
  · rintro h ⟨n,s,b⟩
    have k := (run_iff v f _).mpr ⟨n,s,b,rfl⟩
    rw [h] at k
    cases k
  · intro h
    cases k : run v f with
    | none => rfl
    | some r =>
      obtain ⟨n,s,b,_⟩ := (run_iff ..).mp k
      exact (h ⟨n,s,b⟩).elim

theorem insufficient (v : Means.Reading) (f : File)
    (h : f.inventory.exhaustive≠.yes ∨ f.inventory.identified≠.yes ∨
      f.inventory.compatible≠.yes) : run v f=none := by
  rw [missing_iff]
  rintro ⟨_,_,b⟩
  exact h.elim (fun k => k b.verified.full) fun q =>
    q.elim (fun k => k b.verified.identity) (fun k => k b.verified.joint)

theorem limits_iff (v : Means.Reading) {f : File} {n : Nat} {s : Register.Ledger}
    (b : Basis f n s) (z : Nat) :
    (output v f n s).limits.allows z=true ↔
    ∃ x, Remaining f n s x ∧ min f.docket.relation.bound (access v x (maximum f s))=z :=
  fixedForm _ _ _ _ _ _ _ (bounds b).1 (bounds b).2




theorem correspondence (v : Means.Reading) (f : File) (cash net left n m z : Nat) :
    (∃ r, run v f=some r ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧ r.gate=n ∧
      r.available=m ∧ r.limits.allows z=true) ↔
    ∃ s, Basis f n s ∧ s.money f.main.b.key=cash ∧ s.offset f.main.b.key=net ∧
      left+(cash+net)=f.main.b.units ∧ Plan f s m ∧ (∀ q, Plan f s q → q ≤ m) ∧
      ∃ x, Remaining f n s x ∧ min f.docket.relation.bound (access v x m)=z := by
  constructor
  · rintro ⟨r,k,u,w,l,g,a,e⟩
    obtain ⟨p,s,b,rfl⟩ := (run_iff ..).mp k
    simp only [output] at u w l g a
    subst cash net left n m
    have best := (greatest f s _).mp rfl
    exact ⟨s,b,rfl,rfl,(conservation f b.verified s b.posted).1,best.1,best.2,
      (limits_iff v b z).mp e⟩
  · rintro ⟨s,b,rfl,rfl,paid,k,g,x,c,e⟩
    have eq := (greatest f s m).mpr ⟨k,g⟩
    rw [eq] at e
    have bal := (conservation f b.verified s b.posted).1
    unfold Register.used at bal
    exact ⟨_,(run_iff v f _).mpr ⟨n,s,b,rfl⟩,rfl,rfl,Nat.add_right_cancel (bal.trans paid.symm),
      rfl,eq.symm,(limits_iff v b z).mpr ⟨x,c,e⟩⟩

theorem intact (v : Means.Reading) (f : File) (r : Outcome) (ok : run v f=some r) :
    r.left+(r.cash+r.net)=f.main.b.units ∧ r.available ≤ r.left ∧
    (∃ z, r.limits.allows z=true) ∧
    ∀ z, r.limits.allows z=true → z ≤ r.left ∧ z ≤ r.gate ∧ z ≤ f.docket.relation.bound := by
  obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp ok
  have bal := (conservation f b.verified s b.posted).1
  obtain ⟨d,p⟩ := bounds b
  refine ⟨bal,Nat.min_le_left ..,?_,?_⟩
  · have h := (live _ _ _ 0 d p).1
    exact ⟨_,(limits_iff v b _).mpr ⟨_,h,rfl⟩⟩
  · intro z q
    have l := notSpent v _ _ _ _ _ _ z d p q
    change z ≤ Register.room s f.main ∧ z ≤ n ∧ _
    unfold used at l
    omega

def examine (v : Means.Reading) (f : File) :=
  (run v f).map fun r => Evidence.conclude (ends r.limits) (answerAt f.demand.what.amount)



theorem answers (v : Means.Reading) (f : File) (e : Evidence) (ok : examine v f=some e)
    (a : Bool) :
    e.allows a=true ↔ ∃ n s x, Basis f n s ∧ Remaining f n s x ∧
      (a=true ↔ Allowed v f s x f.demand.what.amount) := by
  obtain ⟨r,j,rfl⟩ := Option.map_eq_some'.mp ok
  rw [Evidence.conclude_iff,ends_iff]
  constructor
  · rintro ⟨z,y,h⟩
    obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp j
    obtain ⟨x,m,rfl⟩ := (limits_iff v b _).mp y
    have pos := b.verified.link.2.2.2.2.2.2.1
    exact ⟨n,s,x,b,m,by rw [allowed_iff _ _ _ _ _ pos,←h,answerAt,decide_eq_true_eq]⟩
  · rintro ⟨n,s,x,b,m,y⟩
    have eq := Option.some.inj (j.symm.trans ((run_iff v f _).mpr ⟨n,s,b,rfl⟩))
    rw [eq]
    refine ⟨_,(limits_iff v b _).mpr ⟨x,m,rfl⟩,?_⟩
    rw [allowed_iff _ _ _ _ _ b.verified.link.2.2.2.2.2.2.1] at y
    cases a <;> simp [answerAt] at y ⊢ <;> exact y




theorem capAccess (v : Means.Reading) (x m left : Nat) (le : x ≤ left) :
    access v x (min left m)=access v x m := by
  cases v <;> simp only [access] <;> repeat' first | omega | split

theorem legacyForm (v : Means.Reading) (o n u a b bound z : Nat) (hn : n ≤ o) (hu : u ≤ o) :
    (amounts v o n u a b bound).allows z=true ↔
      ∃ k, admissible ⟨a,b,k⟩=true ∧
        (amounts v o n u (min (o-u) (union ⟨a,b,k⟩)) 0 bound).allows z=true := by
  rw [amounts_iff _ _ _ _ _ _ _ _ hn hu]
  simp only [fixedForm _ _ _ _ _ _ _ hn hu]
  constructor
  · rintro ⟨x,k,c,g,e⟩
    have le := (same _ _ _ _ _ _ c).1
    exact ⟨k,g,x,c,by rw [capAccess _ _ _ _ (by omega),e]⟩
  · rintro ⟨k,g,x,c,e⟩
    have le := (same _ _ _ _ _ _ c).1
    rw [capAccess _ _ _ _ (by omega)] at e
    exact ⟨x,k,c,g,e⟩



theorem legacy (v : View) (a : Docket) (t : Moment) (rows : List (Choice × Opinion))
    (ok : consult v a t=some rows) (c : Choice) (r : Result) (h : (c,.found r) ∈ rows)
    (z : Nat) :
    r.maySeek.allows z=true ↔
      ∃ k, admissible ⟨r.canOffset,r.canDebit,k⟩=true ∧
        (amounts v.treatment a.facts.principal.b.units r.refusedOrLate
          (r.booked.cash+r.booked.net)
          (min r.booked.principalLeft (union ⟨r.canOffset,r.canDebit,k⟩)) 0
          a.relation.bound).allows z=true := by
  obtain ⟨_,_,n,s,b,j,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp h
  obtain ⟨hn,hu,_⟩ := numeric v a t c n s b j
  exact legacyForm _ _ _ _ _ _ _ _ hn hu

theorem contained {α : Type} (value : α → Nat) (xs : List α) (x : α) (m : x ∈ xs) :
    value x ≤ sumBy value xs := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    rw [sumBy]
    rcases List.mem_cons.mp m with rfl|k
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih k) (Nat.le_add_left ..)

theorem included {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s)
    (w : Way) (m : w ∈ f.roster) :
    capacity f s w ≤ sumBy (poolMax f s) f.inventory.pools := by
  obtain ⟨g,h,e,k,rfl⟩ := (noOmission f b.verified w).mp m
  apply Nat.le_trans _ (contained _ _ _ h)
  exact Nat.le_min.mpr ⟨b.coherent g h e k _ ((usable_iff ..).mpr (Nat.le_refl _)),
    contained (fun r : Entry => capacity f s r.way) g.rows e k⟩

theorem sumBound (f : File) (s : Register.Ledger) (groups : List Pool) :
    sumBy (poolMax f s) groups ≤ sumBy (capacity f s) ((groups.bind Pool.rows).map Entry.way) := by
  have append (xs ys : List Entry) :
      sumBy (capacity f s) ((xs++ys).map Entry.way) =
      sumBy (fun e : Entry => capacity f s e.way) xs + sumBy (capacity f s) (ys.map Entry.way) := by
    induction xs <;> simp_all [sumBy,List.map_append,Nat.add_assoc]
  induction groups with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    change poolMax f s a + sumBy (poolMax f s) xs ≤
      sumBy (capacity f s) ((a.rows ++ xs.bind Pool.rows).map Entry.way)
    rw [append]
    exact Nat.add_le_add (Nat.min_le_right ..) ih

theorem pairSum (value : Way → Nat) (a b : Way) (xs : List Way)
    (p : Pairwise apart xs) (q : ∀ w ∈ xs, w=a ∨ w=b) :
    sumBy value xs ≤ value a + value b := by
  have diff (x y : Way) (h : apart x y=true) : x≠y := by
    intro eq
    subst y
    cases x <;> simp [apart] at h
  have one (w : Way) (l : List Way) (k : Pairwise apart l) (same : ∀ u ∈ l, u=w) :
      sumBy value l ≤ value w := by
    cases l with
    | nil => exact Nat.zero_le _
    | cons u us =>
      have eq := same u (by simp)
      cases us with
      | nil => simp [sumBy,eq]
      | cons x ys =>
        exact (diff u x (k.1 x (by simp)) (eq.trans (same x (by simp)).symm)).elim
  cases xs with
  | nil => exact Nat.zero_le _
  | cons w ws =>
    have tail (y) (m : y ∈ ws) : w≠y ∧ (y=a ∨ y=b) :=
      ⟨diff w y (p.1 y m),q y (List.mem_cons.mpr (.inr m))⟩
    rcases q w (by simp) with rfl|rfl
    · exact Nat.add_le_add_left (one _ ws p.2 fun y m =>
        (tail y m).2.resolve_left (Ne.symm (tail y m).1)) _
    · rw [Nat.add_comm (value a)]
      exact Nat.add_le_add_left (one _ ws p.2 fun y m =>
        (tail y m).2.resolve_right (Ne.symm (tail y m).1)) _

def previous (v : Means.Reading) (f : File) : View := {law:=f.law,treatment:=v}




theorem single (v : Means.Reading) (f : File) (r : Outcome)
    (ok : run v f=some r) (only : f.extra=[]) :
    ∃ rows old k, consult (previous v f) f.docket f.time=some rows ∧
      (f.choice,Opinion.found old) ∈ rows ∧
      old.booked.principalLeft=r.left ∧ old.booked.cash=r.cash ∧ old.booked.net=r.net ∧
      old.refusedOrLate=r.gate ∧ old.refusedLeft=r.unpaidPart ∧
      admissible ⟨old.canOffset,old.canDebit,k⟩=true ∧
      r.available=min r.left (union ⟨old.canOffset,old.canDebit,k⟩) ∧
      ∀ z, r.limits.allows z=true ↔
        ∃ x, r.unpaidPart.has x ∧
          min f.docket.relation.bound (access v x (union ⟨old.canOffset,old.canDebit,k⟩))=z := by
  obtain ⟨n,s,b,rfl⟩ := (run_iff ..).mp ok
  let a := Way.net f.docket.facts
  let c := Way.bank f.docket.bank
  have cover : ∀ w ∈ f.inventory.ways, w=a ∨ w=c := by
    intro w h
    simpa [File.roster,only,a,c] using b.verified.roster.complete w h
  have upper := Nat.le_trans (sumBound f s f.inventory.pools)
    (pairSum (capacity f s) a c f.inventory.ways b.verified.roster.listed cover)
  have lower := Nat.max_le.mpr
    ⟨included b a (by simp [a,File.roster]),included b c (by simp [c,File.roster])⟩
  obtain ⟨k,hk,eq⟩ := (all_unions ..).mpr ⟨lower,upper⟩
  have j := (ledger_iff _ b.verified _).mpr b.posted
  rw [singleBook _ only] at j
  have consults := (consult_iff (previous v f) f.docket f.time _).mpr ⟨n,b.heard,rfl⟩
  have row := (found_iff _ _ _ _ consults f.choice _).mpr
    ⟨known _ b.verified.roster,rfl,n,s,b.heard,j,rfl⟩
  refine ⟨_,_,k,consults,row,rfl,rfl,rfl,rfl,rfl,hk,?_,?_⟩
  · exact congrArg (min (Register.room s f.main)) eq.symm
  · intro z
    rw [limits_iff v b]
    change _ ↔ ∃ x, (unpaid f.main.b.units n (used f s)).has x ∧
      min f.docket.relation.bound (access v x (union ⟨capacity f s a,capacity f s c,k⟩))=z
    rw [eq]
    simp only [unpaid_iff _ _ _ _ (bounds b).1 (bounds b).2,Remaining,maximum]
    apply exists_congr
    intro x
    apply and_congr_right
    intro e
    have le : x ≤ Register.room s f.main := by
      have t := (same _ _ _ _ _ _ e).1
      simp only [Register.room,used] at *
      omega
    rw [capAccess _ _ _ _ le]




theorem blocked_iff {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s) :
    (∀ v z, (output v f n s).limits.allows z=true → z=0) ↔
      Plan f s (min n (Register.room s f.main)) := by
  have bal := (conservation f b.verified s b.posted).1
  change Register.room s f.main + used f s=f.main.b.units at bal
  constructor
  · intro block
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := b.heard
    have pos := h.2.2.2.2.2.1
    have high : Remaining f n s (min n (Register.room s f.main)) := by
      rw [Remaining,Register.room]
      exact (live _ _ _ 0 (bounds b).1 (bounds b).2).2
    have zero := block .uncovered _ ((limits_iff _ b _).mpr ⟨_,high,rfl⟩)
    rw [plan_iff]
    simp only [access] at zero
    omega
  · intro full v z allowed
    obtain ⟨x,c,rfl⟩ := (limits_iff _ b _).mp allowed
    have l := same _ _ _ _ _ _ c
    apply barrier
    rw [plan_iff] at full ⊢
    omega




structure Failure where
  paper : Presentation.Tried.File
  title : String
  sameAccount : Evidence

def attempt (v : Means.Reading) (f : File) (i : Failure) : Option Outcome := do
  let a := f.docket
  let t := i.paper.instruction.time
  let d := Presentation.Tried.earlier a i.paper
  let n ← hear d t
  let s ← Register.report f.book (policy f.law) a.entries t
  let x := report (previous v f) d t n f.choice s
  if i.sameAccount == .yes && decide (Entry.mk i.title (.bank a.bank) ∈ f.inventory.rows) &&
      Presentation.Tried.supported a f.demand i.paper x then run v f else none

def Failed (v : Means.Reading) (f : File) (i : Failure) :=
  let a := f.docket
  let t := i.paper.instruction.time
  let d := Presentation.Tried.earlier a i.paper
  ∃ n s, HearingAt d t n ∧
    Trace.Admissible (Register.through a.entries t) ∧
    Register.Sequence f.book (policy f.law) {} (Register.through a.entries t) s ∧
    i.sameAccount=.yes ∧ Entry.mk i.title (.bank a.bank) ∈ f.inventory.rows ∧
    Presentation.Tried.Proven a f.demand i.paper (report (previous v f) d t n f.choice s)

theorem attempt_iff (v : Means.Reading) (f : File) (i : Failure) (r : Outcome) :
    attempt v f i=some r ↔ Failed v f i ∧ run v f=some r := by
  have guard (b : Bool) :
      (if b then run v f else none)=some r ↔ b=true ∧ run v f=some r := by
    cases b <;> simp
  simp only [attempt,Failed,bind,Option.bind_eq_some,guard,hear_iff,Register.report_iff,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Presentation.Tried.support,and_assoc]
  constructor
  · rintro ⟨n,h,s,g,j,u,m,b,k⟩
    exact ⟨⟨n,s,h,g,j,u,m,b⟩,k⟩
  · rintro ⟨⟨n,s,h,g,j,u,m,b⟩,k⟩
    exact ⟨n,h,s,g,j,u,m,b,k⟩

theorem noTransfer (v : Means.Reading) (f : File) (i : Failure) (r : Outcome)
    (h : attempt v f i=some r) :
    let x := i.paper.instruction
    f.docket.history.request.time.earlier x.time=true ∧ x.time.earlier f.time=true ∧
    x.accepted=true ∧ x.transferred=0 ∧ i.paper.before.funds.amount=0 ∧
    r.left+(r.cash+r.net)=f.main.b.units := by
  obtain ⟨⟨_,_,_,_,_,_,_,sep,_,failed,_⟩,ok⟩ := (attempt_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,accepted,_,_,zero,cash⟩ := (empty_iff ..).mp failed
  simp only [Presentation.Tried.independent,Bool.and_eq_true] at sep
  exact ⟨sep.1.1.1.1.1.1,sep.1.1.1.1.1.2,accepted,zero,cash,(intact _ _ _ ok).1⟩

end Dogma.Secondary.Means.Instant.Several
