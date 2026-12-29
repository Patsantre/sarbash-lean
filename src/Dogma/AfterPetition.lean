import Dogma.AfterPetitionUnits
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Dogma.Joined.Payments.AfterPetition
open Backstop (Inquiry according)

structure Decision where
  plan : Plan
  journal : Journal
  preserved : Nat
  broad : Nat
  withinClaim : Option Nat
  entireBalance : Option Nat

structure Report where
  file : File
  numbering : Numbering
  inquiry : Backstop.Status
  refusal : Option Issue
  rows : List Decision


def collect (f : Events) (p : Plan) (z : Journal) (x : Option Inquiry) (n : Nat) :=
  match x with
  | none => none
  | some a =>
    if a.caseId = Backstop.ticket f then
      some (Personal.Plea.allow (Backstop.defence f p a n) z.final.openDebt 0)
    else none

theorem collect_eq (f p z x n) (u : n ≤ z.final.openDebt)
    (k : ¬ f.InTime → n = 0) :
    collect f p z x n = according f x n := by
  cases x with
  | none => rfl
  | some a =>
    by_cases s : a.caseId = Backstop.ticket f
    · by_cases d : a.personal = .expiryPleadedBySurety ∨ a.borrowed = .expiryPleadedBySurety
      · rcases d with d|d <;>
          simp [collect,Backstop.defence,Personal.Plea.allow,according,s,d]
      · have v := not_or.mp d
        cases e : f.presented p with
        | false =>
          have m := k (mt (f.timely p).mpr (Bool.eq_false_iff.mp e))
          simp [collect,Backstop.defence,Personal.Plea.allow,according,s,e,m]
        | true =>
          simp [collect,Backstop.defence,Personal.Plea.allow,according,s,e,v.1,v.2,Nat.min_eq_left u]
    · simp [collect,according,s]

def decideRow (f : Events) (r : Numbering) (x : Option Inquiry) (p : Plan) (z : Journal) : Decision :=
  let n := narrow f p z r
  let w := wide f p z r
  ⟨p,z,n,w,collect f p z x n,collect f p z x w⟩

def build (b : File) (r : Numbering) (x : Option Inquiry) (p : Plan) :=
  decideRow b.original r x p (record b p)



def evaluate (b : File) (r : Numbering) (x : Option Inquiry := none) : Report :=
  ⟨b,r,Backstop.status b.original x,issue b,
   if issue b = none then b.original.plans.map (build b r x) else []⟩

def answer (b : File) (r : Numbering) (x : Option Inquiry) (p : Plan) :=
  if issue b = none ∧ b.original.other.noBar.allows p.noBar = true then some (build b r x p) else none

def Supported (b : File) (r : Numbering) (x : Option Inquiry) (d : Decision) :=
  Recorded b d.plan d.journal ∧ Sizes b.original d.journal r d.preserved d.broad ∧
  d.withinClaim = according b.original x d.preserved ∧
  d.entireBalance = according b.original x d.broad

theorem row_iff (b r x p d) :
    d ∈ (evaluate b r x).rows ∧ d.plan = p ↔
    Sound b ∧ b.original.other.noBar.allows p.noBar = true ∧ build b r x p = d := by
  simp only [evaluate,←check]
  split
  · next h =>
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨q,u,rfl⟩,rfl⟩
      exact ⟨h,(b.original.listed q).mp u,rfl⟩
    · rintro ⟨_,u,rfl⟩
      exact ⟨⟨p,(b.original.listed p).mpr u,rfl⟩,rfl⟩
  · next h => simp [h]

theorem sameAnswer (b r x p d) :
    answer b r x p = some d ↔ d ∈ (evaluate b r x).rows ∧ d.plan = p := by
  rw [row_iff,answer,←check]
  split
  · next h => simp [h.1,h.2]
  · next h => simp [←and_assoc,h]

theorem unique (b r x d e) (m : d ∈ (evaluate b r x).rows)
    (n : e ∈ (evaluate b r x).rows) (same : d.plan = e.plan) : d = e :=
  Option.some.inj (((sameAnswer _ _ _ _ _).mpr ⟨m,same⟩).symm.trans
    ((sameAnswer _ _ _ _ _).mpr ⟨n,rfl⟩))

theorem criterion (b r x d) : d ∈ (evaluate b r x).rows ↔ Supported b r x d := by
  have eq (p z) (h : Recorded b p z) :
      collect b.original p z x (narrow b.original p z r) = according b.original x (narrow b.original p z r) ∧
      collect b.original p z x (wide b.original p z r) = according b.original x (wide b.original p z r) := by
    obtain ⟨_,u,v,w,_,k,_⟩ := h.limits r
    exact ⟨collect_eq _ _ _ _ _ (Nat.le_trans u (Nat.le_trans v w)) (fun g => (k g).1),
      collect_eq _ _ _ _ _ (Nat.le_trans v w) (fun g => (k g).2)⟩
  constructor
  · intro m
    obtain ⟨s,a,e⟩ := (row_iff b r x d.plan d).mp ⟨m,rfl⟩
    have h := (record_iff b d.plan _).mpr ⟨s,a,rfl⟩
    have v : Supported b r x (build b r x d.plan) :=
      ⟨h,(h.sizes r _ _).mp ⟨rfl,rfl⟩,eq _ _ h⟩
    rwa [e] at v
  · rcases d with ⟨p,z,n,w,i,j⟩
    rintro ⟨h,t,m,k⟩
    change Recorded b p z at h
    obtain ⟨s,a,y⟩ := (record_iff ..).mp h
    obtain ⟨e,g⟩ := (h.sizes r n w).mpr t
    obtain ⟨l,u⟩ := eq p z h
    refine ((row_iff b r x p _).mpr ⟨s,a,?_⟩).1
    dsimp only at m k
    rw [e] at l
    rw [g] at u
    simp only [build,y,decideRow,l,u,e,g,m,k]

theorem liftRow (b r x p y) :
    Sound b ∧ (p,y) ∈ (Payments.evaluate (prior b)).decisions ↔
    ∃ d ∈ (evaluate b r x).rows, d.plan = p ∧ d.journal.snapshot = y := by
  constructor
  · rintro ⟨s,m⟩
    obtain ⟨e,_,a⟩ := samePlan _ _ _ m
    exact ⟨_,((row_iff b r x p _).mpr ⟨s,a,rfl⟩).1,rfl,e.symm⟩
  · rintro ⟨d,m,rfl,rfl⟩
    have h := ((criterion ..).mp m).1
    exact ⟨h.1,h.before⟩

theorem eachPlan (b r x p) :
    (∃ d ∈ (evaluate b r x).rows, d.plan = p) ↔
    Sound b ∧ b.original.other.noBar.allows p.noBar = true := by
  constructor
  · rintro ⟨d,m,e⟩
    have k := (row_iff ..).mp ⟨m,e⟩
    exact ⟨k.1,k.2.1⟩
  · rintro ⟨s,a⟩
    exact ⟨_,(row_iff ..).mpr ⟨s,a,rfl⟩⟩

theorem noRows (b r x) : (evaluate b r x).rows = [] ↔ (evaluate b r x).refusal ≠ none := by
  change _ ↔ issue b ≠ none
  constructor
  · intro m g
    have s := (check b).mp g
    obtain ⟨k,y,t⟩ := (Payments.each _ .could .free).mpr (priorOK b s)
    obtain ⟨d,v,_⟩ := (liftRow b r x _ _).mp ⟨s,t⟩
    rw [m] at v
    cases v
  · intro m
    exact if_neg m

theorem bothOpen (b r x t a) (s : Sound b) :
    ((∃ d ∈ (evaluate b r x).rows, d.plan = Plan.mk t a true) ∧
     (∃ d ∈ (evaluate b r x).rows, d.plan = Plan.mk t a false)) ↔
    b.original.other.noBar = .unknown := by
  rw [eachPlan,eachPlan]
  simp only [s,true_and]
  cases b.original.other.noBar <;> decide




theorem threshold (b r x d) (m : d ∈ (evaluate b r x).rows) (i : Nat) (pos : 0 < i) :
    let f := b.original
    let z := d.journal
    let a := lower f z r
    (i ≤ d.preserved ↔ f.InTime ∧ max a (lost f z) + i ≤ f.security.limit ∧
      max a (lost f z) + i ≤ a + f.court.amount) ∧
    (i ≤ d.broad ↔ (∃ j, Survives f z r j) ∧ i ≤ z.final.secured) := by
  obtain ⟨h,k,_⟩ := (criterion ..).mp m
  obtain ⟨u,v⟩ := (h.sizes ..).mpr k
  dsimp only
  rw [←u,←v,←h.positive,←Events.timely b.original d.plan]
  constructor
  · dsimp only [narrow]
    split
    · next t => simp only [t,true_and]; omega
    · next t => simp [t,Nat.not_le_of_gt pos]
  · unfold wide
    split <;> omega

theorem noDouble (b r x d) (m : d ∈ (evaluate b r x).rows) :
    let z := d.journal
    d.preserved ≤ d.broad ∧ d.broad ≤ z.final.secured ∧
    z.paid + z.snapshot.setoff.used + d.broad ≤ b.original.principal.amount ∧
    (z.final.openDebt = 0 → d.preserved = 0 ∧ d.broad = 0) ∧
    (∀ j, Survives b.original z r j → z.charges b.original j = 0) := by
  obtain ⟨h,k,_⟩ := (criterion ..).mp m
  obtain ⟨u,v⟩ := (h.sizes ..).mpr k
  rw [←u,←v]
  obtain ⟨_,a,c,_,e,_,q⟩ := h.limits r
  exact ⟨a,c,e,q,fun _ s => s.2.2.1⟩



def Decision.history (d : Decision) : Conclusion :=
  let z := d.journal
  {z.snapshot with
    secondPart := ⟨z.snapshot.secondPart.entries ++ z.tail.entries,z.final⟩
    written := z.final.openDebt
    preserved := d.preserved}

def view (f : Events) (d : Decision) : Backstop.Row :=
  ⟨d.plan,d.history,Backing.capacity (Backstop.document f d.history),
    Backstop.current f d.plan d.history,d.broad,d.withinClaim,d.entireBalance⟩

theorem capacities (b r x d) (m : d ∈ (evaluate b r x).rows) :
    let v := view b.original d
    v.face = some (min b.original.security.limit d.journal.final.openDebt) ∧
    v.atClose = some d.journal.final.secured ∧
    v.history.holder = b.original.sale.buyer ∧
    (Backstop.document b.original v.history).instrument.principalLimit =
      some b.original.security.limit := by
  have h := ((criterion ..).mp m).1
  have ok := h.1.1
  have sides := b.original.parties ok
  have le : d.journal.final.openDebt ≤ b.original.principal.amount := by
    have q := h.books.2.1
    omega
  have a : Backing.capacity (Backstop.document b.original d.history) =
      some (min b.original.security.limit d.journal.final.openDebt) :=
    Backstop.linkedCapacity _ _ _ _ sides.2.1 sides.2.2.1 sides.2.2.2.2.2.1 le
  refine ⟨a,?_,h.2.2.1.1,rfl⟩
  change Backstop.current _ _ _ = _
  rw [Backstop.current,a,Option.map,h.cover.2.1]
  have t : Backstop.afterSetoff b.original d.plan d.history =
      Backstop.afterSetoff b.original d.plan d.journal.snapshot := rfl
  rw [t]
  congr 1
  cases e : d.plan.toward <;> simp [Backstop.afterSetoff,e] <;> omega

theorem oldAmounts (b x p) (g : Regular b) (a : b.original.other.noBar.allows p.noBar = true) :
    view b.original (build b (.filed 0) x p) =
      Backstop.row b.original x p (result b p) := by
  have s := (oldDomain b).mp g
  have m := ((row_iff b (.filed 0) x p _).mpr ⟨s.1,a,rfl⟩).1
  have u := (criterion ..).mp m
  have v : (p,result b p) ∈ (Payments.evaluate b).decisions :=
    (run_iff ..).mpr ⟨g,a,(result_iff _ g _ _).mp rfl⟩
  let d := build b (.filed 0) x p
  have k : d.journal = ⟨result b p,⟨[],(result b p).secondPart.balance⟩⟩ := by
    obtain ⟨c,e,_⟩ := oldFilters b s.2
    simp only [d,build,decideRow,record,extend,c,e,applyAll]
  have pr : d.preserved = (result b p).preserved := by
    have t := ((u.1.sizes ..).mpr u.2.1).1
    rw [←t]
    by_cases time : b.original.InTime
    · rw [(u.1.formulas time).2.1,k,(Backstop.bothLimits b p _ v).1 time |>.1]
      simp [Journal.atFiling,Journal.final]
    · exact ((u.1.limits _).2.2.2.2.2.1 time).1.trans (Backstop.missed _ _ _ v time).symm
  have w : d.broad = Backstop.beyond (result b p) := by
    have t := (u.1.sizes ..).mpr u.2.1
    rw [←t.2,wide,t.1,pr,k]
    rfl
  have i : d.history = result b p := by
    rw [Decision.history,k,pr]
    simp [Journal.final,result]
  have j : d.withinClaim = Backstop.collectible b.original p (result b p) x := by
    rw [u.2.2.1,pr,(Backstop.resolved _ _ _ x v).1]
  have y : d.entireBalance = Backstop.extended b.original p (result b p) x := by
    rw [u.2.2.2,w,(Backstop.resolved _ _ _ x v).2]
  change view b.original d = _
  rw [view,i,w,j,y]
  rfl

def project (s : Report) : Backstop.Report :=
  ⟨⟨s.file,s.refusal,s.rows.map (fun d => (d.plan,d.history))⟩,s.inquiry,s.rows.map (view s.file.original)⟩

theorem oldRows (b x) (g : AllBefore b) :
    (evaluate b (.filed 0) x).rows.map (view b.original) = (Backstop.study b x).rows := by
  have eq := (oldFilters b g).2.2
  by_cases ok : Regular b
  · have s := (oldDomain b).mp ok
    have e : issue b = none := (check b).mpr s.1
    change (if issue b = none then _ else []).map _ =
      (Payments.rows b).map _
    rw [if_pos e,Payments.rows,if_pos ((ready b).mpr ok),List.map_map,List.map_map]
    have same (xs : List Plan) (a : ∀ p ∈ xs, b.original.other.noBar.allows p.noBar = true) :
        xs.map (view b.original ∘ build b (.filed 0) x) =
        xs.map (fun p => Backstop.row b.original x p (result b p)) := by
      induction xs with
      | nil => rfl
      | cons p ps ih =>
        rw [List.map,List.map,Function.comp_apply,oldAmounts b x p ok (a p (List.mem_cons_self ..)),
          ih (fun q l => a q (List.mem_cons_of_mem _ l))]
    exact same _ (fun p m => (b.original.listed p).mp m)
  · have e : reason b ≠ none := mt (explanation b).mp ok
    have t : issue b ≠ none := by rw [eq];exact e
    have m : (Payments.evaluate b).decisions = [] := (refusal b).mpr e
    simp only [evaluate,if_neg t,Backstop.study,m,List.map]

theorem previous (b x) (g : AllBefore b) :
    project (evaluate b (.filed 0) x) = Backstop.study b x := by
  have eq := oldRows b x g
  have u := (Backstop.previous b x).2
  rw [←eq,List.map_map] at u
  change (evaluate b (.filed 0) x).rows.map (fun d => (d.plan,d.history)) =
    (Payments.evaluate b).decisions at u
  have e : (evaluate b (.filed 0) x).refusal = (Payments.evaluate b).refusal :=
    (oldFilters b g).2.2
  change Backstop.Report.mk ⟨b,_,_⟩ _ ((evaluate b (.filed 0) x).rows.map (view b.original)) = _
  rw [e,u,eq]
  rfl


theorem appendBalance (f a xs ys) :
    (applyAll f a (xs ++ ys)).balance =
      (applyAll f (applyAll f a xs).balance ys).balance := by
  induction xs generalizing a with
  | nil => rfl
  | cons x _xs ih => exact ih (post f a x).after



theorem noReversal {b c p z v} (h : Recorded b p z) (g : Recorded c p v)
    (same : prior b = prior c) (xs) (extra : later c = later b ++ xs)
    (r : Numbering) (fixed : r ≠ .closing) :
    z.snapshot = v.snapshot ∧ v.final.openDebt ≤ z.final.openDebt ∧
    v.final.secured ≤ z.final.secured ∧
    (∀ j, Survives c.original v r j → Survives b.original z r j) ∧
    narrow c.original p v r ≤ narrow b.original p z r ∧
    wide c.original p v r ≤ wide b.original p z r := by
  have eq : b.original = c.original := by exact (congrArg File.original same : (prior b).original = (prior c).original)
  have y := (samePlan _ _ _ h.before).1
  rw [same,← (samePlan _ _ _ g.before).1] at y
  have a : z.atFiling = v.atFiling :=
    congrArg Tape.balance (congrArg Conclusion.secondPart y)
  have t : v.final = (applyAll b.original z.final xs).balance := by
    unfold Journal.final
    rw [← g.continueFrom,extra,←eq,←a,appendBalance,h.continueFrom]
  obtain ⟨_,_,q,w,_⟩ := total b.original _ h.tailFacts.2.2.2.2 xs
  have amt : v.final.openDebt ≤ z.final.openDebt ∧ v.final.secured ≤ z.final.secured := by
    rw [t]
    exact ⟨by omega,by omega⟩
  have l : lower c.original v r = lower b.original z r := by
    cases r with
    | initial => rfl
    | filed => simp only [lower,eq,a]
    | closing => contradiction
  refine ⟨y,amt.1,amt.2,?_,?_⟩
  · intro j
    rw [←g.units,←h.units]
    simp only [testUnit,l,lost,eq,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨k,u,o⟩
    exact ⟨k,by omega,o⟩
  · have bound : narrow c.original p v r ≤ narrow b.original p z r := by
      dsimp only [narrow]
      rw [l,eq]
      simp only [lost,eq]
      split <;> omega
    refine ⟨bound,?_⟩
    unfold wide
    split <;> split <;> omega


theorem cuts (b : File) (s : Sound b) :
    early b = early (prior b) ∧ late b = late (prior b) ++ later b := by
  have a : ∀ x ∈ later b, x.time.earlier b.original.testAt = false := by
    intro x m
    have k := Moment.trans (testBefore _ s.1) (((between b s x).mp m).2.1)
    apply Bool.eq_false_iff.mpr
    intro u
    simp only [Moment.before_iff] at k u
    omega
  have k (xs : List (Item Delivery)) (m : ∀ x ∈ xs, x.time.earlier b.original.testAt = false) :
      xs.filter (fun x => x.time.earlier b.original.testAt) = [] ∧
      xs.filter (fun x => !x.time.earlier b.original.testAt) = xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨u,v⟩ := ih (fun y t => m y (List.mem_cons_of_mem _ t))
      simp [List.filter,m x (List.mem_cons_self ..),u,v]
  obtain ⟨l,r⟩ := k _ a
  have distribute (xs ys : List (Item Delivery)) (u : Item Delivery → Bool) :
      (xs ++ ys).filter u = xs.filter u ++ ys.filter u := by
    induction xs with
    | nil => rfl
    | cons x _xs ih => cases e : u x <;> simp [List.filter,e,ih]
  unfold early late
  rw [← partition b s,distribute,distribute,l,r,List.append_nil]
  exact ⟨rfl,rfl⟩

theorem appendEntries (f a xs ys) :
    (applyAll f a (xs ++ ys)).entries =
      (applyAll f a xs).entries ++ (applyAll f (applyAll f a xs).balance ys).entries := by
  induction xs generalizing a with
  | nil => rfl
  | cons x _xs ih => exact congrArg (List.cons (post f a x)) (ih (post f a x).after)

theorem appendTape (f a xs ys) :
    applyAll f a (xs ++ ys) =
      ⟨(applyAll f a xs).entries ++ (applyAll f (applyAll f a xs).balance ys).entries,
        (applyAll f (applyAll f a xs).balance ys).balance⟩ := by
  rw [←appendEntries,←appendBalance]




theorem sameLedger (b r x d) (m : d ∈ (evaluate b r x).rows) :
    d.history = {result b d.plan with preserved := d.preserved} := by
  have h := ((criterion ..).mp m).1
  obtain ⟨a,k⟩ := cuts b h.1
  have v := (record_iff ..).mp h
  rw [Decision.history,←v.2.2]
  simp only [record,extend,Journal.final,result,a,k,appendTape]
  rfl

end Dogma.Joined.Payments.AfterPetition
