import Dogma.ExtraSourceSheets
set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Several.ExtraSource
open Offset



def prior (v : Means.Reading) (f : File) : Option Failure → Prop
  | none => True
  | some t => Failed v f t

def evaluate (v : Means.Reading) (f : File) : Option Failure → Option Outcome
  | none => run v f
  | some t => attempt v f t

theorem evaluate_iff (v : Means.Reading) (f : File) (t : Option Failure) (r : Outcome) :
    evaluate v f t=some r ↔ prior v f t ∧ run v f=some r := by
  cases t <;> simp only [evaluate,prior,attempt_iff,true_and]



def over (f : File) : Bool :=
  match check f, hear f.docket f.time, f.ledger with
  | true, some _, some s => !(budgets f s)
  | _, _, _ => false

def Impossible (f : File) :=
  Verified f ∧ ∃ n s, HearingAt f.docket f.time n ∧ Posted f s ∧ ¬Coherent f s

theorem over_iff (f : File) : over f=true ↔ Impossible f := by
  constructor
  · unfold over
    split
    · rename_i n s c h l
      have k := (check_iff _).mp c
      intro q
      exact ⟨k,n,s,(hear_iff ..).mp h,(ledger_iff _ k _).mp l,
        fun good => by rw [(budgets_iff ..).mpr good] at q; cases q⟩
    · intro h
      cases h
  · rintro ⟨k,n,s,h,l,b⟩
    simp [over,(check_iff _).mpr k,(hear_iff ..).mpr h,(ledger_iff _ k _).mpr l,
      show budgets f s=false from Bool.eq_false_iff.mpr (fun p => b ((budgets_iff ..).mp p))]

theorem disjoint {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s) :
    ¬Impossible f := by
  rw [←over_iff]
  simp [over,(check_iff _).mpr b.verified,(hear_iff ..).mpr b.heard,
    (ledger_iff _ b.verified _).mpr b.posted,(budgets_iff ..).mpr b.coherent]

inductive Status where
  | clash
  | gap
  | found (r : Outcome)
  deriving Repr, DecidableEq

def inspect (v : Means.Reading) (i : Input) (xs : Sheet) : Status :=
  let f := applySheet i.file xs
  match evaluate v f i.failure with
  | some r => .found r
  | none => if over f then .clash else .gap

def rows (v : Means.Reading) (i : Input) :=
  (sheets i).map fun xs => (xs,inspect v i xs)

def Branch (v : Means.Reading) (i : Input) (xs : Sheet) (n : Nat) (s : Register.Ledger) :=
  let f := applySheet i.file xs
  Compatible i xs ∧ prior v f i.failure ∧ Basis f n s

theorem row_iff (v : Means.Reading) (i : Input) (xs : Sheet) (q : Status) :
    (xs,q) ∈ rows v i ↔ Compatible i xs ∧ inspect v i xs=q := by
  simp [rows,List.mem_map,sheets_iff]
  exact ⟨by rintro ⟨_,c,rfl,k⟩; exact ⟨c,k⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩

theorem found_iff (v : Means.Reading) (i : Input) (xs : Sheet) (r : Outcome) :
    (xs,.found r) ∈ rows v i ↔
      ∃ n s, Branch v i xs n s ∧ output v (applySheet i.file xs) n s=r := by
  rw [row_iff]
  constructor
  · rintro ⟨c,h⟩
    unfold inspect at h
    dsimp only at h
    split at h
    · rename_i y e
      cases h
      obtain ⟨p,k⟩ := (evaluate_iff ..).mp e
      obtain ⟨n,s,b,l⟩ := (run_iff ..).mp k
      exact ⟨n,s,⟨c,p,b⟩,l⟩
    · split at h <;> cases h
  · rintro ⟨n,s,⟨c,p,b⟩,rfl⟩
    refine ⟨c,?_⟩
    simp only [inspect,(evaluate_iff ..).mpr ⟨p,(run_iff ..).mpr ⟨n,s,b,rfl⟩⟩]

theorem clash_iff (v : Means.Reading) (i : Input) (xs : Sheet) :
    (xs,.clash) ∈ rows v i ↔ Compatible i xs ∧ Impossible (applySheet i.file xs) := by
  rw [row_iff]
  apply and_congr_right
  intro _
  cases h : evaluate v (applySheet i.file xs) i.failure with
  | none => simp [inspect,h,over_iff]
  | some r =>
    obtain ⟨n,s,b,_⟩ := (run_iff ..).mp ((evaluate_iff ..).mp h).2
    simp [inspect,h,disjoint b]




def clear (v : Means.Reading) (i : Input) :=
  ready i.file && (rows v i).all (fun y => y.2 != .gap)

def Complete (v : Means.Reading) (i : Input) :=
  Prepared i.file ∧ ∀ xs, Compatible i xs →
    Impossible (applySheet i.file xs) ∨ ∃ n s, Branch v i xs n s

theorem clear_iff (v : Means.Reading) (i : Input) : clear v i=true ↔ Complete v i := by
  simp only [clear,Bool.and_eq_true,ready_iff,List.all_eq_true,bne_iff_ne,Complete]
  apply and_congr_right
  intro _
  constructor
  · intro safe xs c
    have m := (row_iff v i xs _).mpr ⟨c,rfl⟩
    cases h : inspect v i xs <;> rw [h] at m
    · exact .inl ((clash_iff ..).mp m).2
    · exact (safe _ m rfl).elim
    · obtain ⟨n,s,b,_⟩ := (found_iff ..).mp m
      exact .inr ⟨n,s,b⟩
  · rintro all ⟨xs,q⟩ m
    obtain ⟨c,rfl⟩ := (row_iff ..).mp m
    rcases all xs c with b|⟨n,s,b⟩
    · rw [((row_iff ..).mp ((clash_iff v i xs).mpr ⟨c,b⟩)).2]
      simp
    · rw [((row_iff ..).mp ((found_iff v i xs _).mpr ⟨n,s,b,rfl⟩)).2]
      simp


def results (v : Means.Reading) (i : Input) :=
  (rows v i).bind fun y => match y.2 with
    | .found r => [r]
    | _ => []

theorem results_iff (v : Means.Reading) (i : Input) (r : Outcome) :
    r ∈ results v i ↔ ∃ xs n s, Branch v i xs n s ∧ output v (applySheet i.file xs) n s=r := by
  simp only [results,Joint.collect,←found_iff]
  constructor
  · rintro ⟨⟨xs,q⟩,m,k⟩
    cases q <;> simp at k
    subst r
    exact ⟨xs,m⟩
  · rintro ⟨xs,m⟩
    exact ⟨_,m,by simp⟩



def possible (v : Means.Reading) (i : Input) (z : Nat) : Option Bool :=
  if clear v i then some ((results v i).any (fun r => r.limits.allows z)) else none

def ask (v : Means.Reading) (i : Input) : Option Evidence :=
  if clear v i then
    some (Evidence.conclude ((results v i).bind fun r => ends r.limits)
      (answerAt i.file.demand.what.amount))
  else none

theorem gap_iff (v : Means.Reading) (i : Input) :
    ask v i=none ↔ ¬ Complete v i := by
  simp [ask,←clear_iff]

def Limit (v : Means.Reading) (i : Input) (z : Nat) :=
  ∃ xs n s m x, let f := applySheet i.file xs
                Branch v i xs n s ∧ Plan f s m ∧ (∀ q, Plan f s q → q ≤ m) ∧
                Remaining f n s x ∧ min f.docket.relation.bound (access v x m)=z

theorem limits_iff (v : Means.Reading) (i : Input) (z : Nat) :
    possible v i z=some true ↔ Complete v i ∧ Limit v i z := by
  have test (c r : Bool) : (if c then some r else none)=some true ↔ c=true ∧ r=true := by
    cases c <;> simp
  rw [possible,test,List.any_eq_true,clear_iff]
  constructor
  · rintro ⟨c,r,m,h⟩
    obtain ⟨xs,n,s,b,rfl⟩ := (results_iff ..).mp m
    obtain ⟨x,k,e⟩ := (Several.limits_iff v b.2.2 z).mp h
    have g := (greatest _ _ _).mp (Eq.refl (maximum (applySheet i.file xs) s))
    exact ⟨c,xs,n,s,_,x,b,g.1,g.2,k,e⟩
  · rintro ⟨c,xs,n,s,m,x,b,a,h,u,e⟩
    have eq := (greatest ..).mpr ⟨a,h⟩
    rw [eq] at e
    exact ⟨c,_,(results_iff ..).mpr ⟨xs,n,s,b,rfl⟩,
      (Several.limits_iff v b.2.2 z).mpr ⟨x,u,e⟩⟩

def CanAnswer (v : Means.Reading) (i : Input) (a : Bool) :=
  ∃ xs n s x, let f := applySheet i.file xs
              Branch v i xs n s ∧ Remaining f n s x ∧
                (a=true ↔ Allowed v f s x i.file.demand.what.amount)



theorem answers {v : Means.Reading} {i : Input} {e : Evidence}
    (ok : ask v i=some e) (a : Bool) :
    e.allows a=true ↔ CanAnswer v i a := by
  unfold ask at ok
  split at ok
  · cases ok
    rw [Evidence.conclude_iff]
    constructor
    · rintro ⟨z,k,y⟩
      obtain ⟨r,m,q⟩ := Joint.collect.mp k
      obtain ⟨xs,n,s,b,rfl⟩ := (results_iff ..).mp m
      obtain ⟨l,h,t⟩ := (ends_iff _ _ _).mp ⟨z,q,y⟩
      obtain ⟨x,u,rfl⟩ := (Several.limits_iff v b.2.2 _).mp h
      have pos : 0<i.file.demand.what.amount := b.2.2.verified.link.2.2.2.2.2.2.1
      exact ⟨xs,n,s,x,b,u,by rw [allowed_iff _ _ _ _ _ pos,←t,answerAt,decide_eq_true_eq]⟩
    · rintro ⟨xs,n,s,x,b,u,y⟩
      have pos : 0<i.file.demand.what.amount := b.2.2.verified.link.2.2.2.2.2.2.1
      rw [allowed_iff _ _ _ _ _ pos] at y
      have h := (Several.limits_iff v b.2.2 _).mpr ⟨x,u,rfl⟩
      obtain ⟨z,k,t⟩ := (ends_iff _ i.file.demand.what.amount a).mpr
        ⟨_,h,by cases a <;> simp [answerAt] at y ⊢ <;> exact y⟩
      exact ⟨z,Joint.collect.mpr ⟨_,(results_iff ..).mpr ⟨xs,n,s,b,rfl⟩,k⟩,t⟩
  · cases ok

theorem existsAnswer (v : Means.Reading) (i : Input) :
    (∃ a, CanAnswer v i a) ↔ ∃ xs n s, Branch v i xs n s := by
  constructor
  · rintro ⟨_,xs,n,s,_,b,_⟩
    exact ⟨xs,n,s,b⟩
  · rintro ⟨xs,n,s,b⟩
    let f := applySheet i.file xs
    have k := bounds b.2.2
    have u : Remaining f n s (n-used f s) := (live _ _ _ 0 k.1 k.2).1
    by_cases h : Allowed v f s (n-used f s) i.file.demand.what.amount
    · exact ⟨true,xs,n,s,_,b,u,iff_of_true rfl h⟩
    · exact ⟨false,xs,n,s,_,b,u,iff_of_false Bool.false_ne_true h⟩

theorem conflict_iff (v : Means.Reading) (i : Input) :
    ask v i=some .conflict ↔
      Prepared i.file ∧ ∀ xs, Compatible i xs → Impossible (applySheet i.file xs) := by
  have bad (e : Evidence) : e=.conflict ↔ ¬∃ a, e.allows a=true := by
    cases e <;> decide
  constructor
  · intro h
    have c : Complete v i := by
      rw [←clear_iff]
      unfold ask at h
      split at h
      · assumption
      · cases h
    refine ⟨c.1,fun xs m => ?_⟩
    rcases c.2 xs m with q|⟨n,s,b⟩
    · exact q
    · obtain ⟨a,t⟩ := (existsAnswer ..).mpr ⟨xs,n,s,b⟩
      exact ((bad _).mp rfl ⟨a,(answers h a).mpr t⟩).elim
  · rintro ⟨p,k⟩
    have c : Complete v i := ⟨p,fun xs m => .inl (k xs m)⟩
    cases h : ask v i with
    | none => exact ((gap_iff ..).mp h c).elim
    | some e =>
      apply congrArg some
      apply (bad _).mpr
      rintro ⟨a,t⟩
      obtain ⟨xs,n,s,x,b,_⟩ := (answers h a).mp t
      exact disjoint b.2.2 (k xs b.1)

theorem unknown_iff (v : Means.Reading) (i : Input) :
    ask v i=some .unknown ↔ Complete v i ∧ CanAnswer v i true ∧ CanAnswer v i false := by
  have both (e : Evidence) : e=.unknown ↔ e.allows true=true ∧ e.allows false=true := by
    cases e <;> decide
  cases h : ask v i with
  | none => simp [(gap_iff ..).mp h]
  | some e =>
    have c : Complete v i := by
      rw [←clear_iff]
      unfold ask at h
      split at h
      · assumption
      · cases h
    rw [Option.some.injEq,both,answers h,answers h]
    simp only [c,true_and]



theorem fixedRows (v : Means.Reading) (i : Input) (p : Prepared i.file)
    (h : Settled i.file) (k : i.together (original (sites i.file))=true) :
    rows v i=[(original (sites i.file),
      match evaluate v i.file i.failure with
      | some r => Status.found r
      | none => if over i.file then .clash else .gap)] := by
  rw [rows,fixedSheets i p h k,List.map_cons,List.map_nil]
  simp only [inspect,unchanged]

theorem fixedLimits (v : Means.Reading) (i : Input) (r : Outcome)
    (k : i.together (original (sites i.file))=true) (ok : evaluate v i.file i.failure=some r) :
    results v i=[r] ∧ (∀ z, possible v i z=some (r.limits.allows z)) ∧
    ask v i=examine v i.file := by
  have a := ((evaluate_iff ..).mp ok).2
  obtain ⟨n,s,b,_⟩ := (run_iff ..).mp a
  have p := ofVerified b.verified
  have q := fixedRows v i p (ofBasis b) k
  rw [ok] at q
  have l : results v i=[r] := by rw [results,q]; rfl
  have c : clear v i=true := by rw [clear,q, (ready_iff _).mpr p]; rfl
  exact ⟨l,fun z => by rw [possible,c,l]; simp,
    by rw [ask,c,l,examine,a]; simp [List.bind,List.join]⟩




theorem correspondence (v : Means.Reading) (i : Input) (xs : Sheet)
    (cash net left n m z : Nat) :
    (∃ r, (xs,.found r) ∈ rows v i ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧
      r.gate=n ∧ r.available=m ∧ r.limits.allows z=true) ↔
    let f := applySheet i.file xs
    Compatible i xs ∧ prior v f i.failure ∧
    ∃ s, Basis f n s ∧ s.money f.main.b.key=cash ∧ s.offset f.main.b.key=net ∧
      left+(cash+net)=f.main.b.units ∧ Plan f s m ∧ (∀ q, Plan f s q → q ≤ m) ∧
      ∃ x, Remaining f n s x ∧ min f.docket.relation.bound (access v x m)=z := by
  dsimp only
  rw [←Several.correspondence]
  constructor
  · rintro ⟨r,h,a⟩
    obtain ⟨u,s,⟨c,p,b⟩,k⟩ := (found_iff ..).mp h
    exact ⟨c,p,r,(run_iff ..).mpr ⟨u,s,b,k⟩,a⟩
  · rintro ⟨c,p,r,h,a⟩
    obtain ⟨u,s,b,k⟩ := (run_iff ..).mp h
    exact ⟨r,(found_iff ..).mpr ⟨u,s,⟨c,p,b⟩,k⟩,a⟩

end Dogma.Secondary.Means.Instant.Several.ExtraSource
