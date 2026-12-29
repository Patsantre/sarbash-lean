import Dogma.ExternalThreeDebt





set_option autoImplicit false
namespace Dogma.Guarantee.ExternalThree
open Autonomy.Pleas (Plea observed)
open Pause (Reason)
open Pause.Maturity (inWindow)
open Pause.Scrutiny (arrives reasons issues known proper attached)

def review (i : File) :=
  if (arrives i.current).through i.cut && Pause.Maturity.distinct i.current i.cut then
    reasons i.current
  else none

def Examined (i : File) (rs : List Reason) :=
  (arrives i.current).through i.cut=true ∧
  (∀ e ∈ i.current.paid, e.time.through i.cut=true → e.uid≠i.current.request.main.demand) ∧
  known i.current=true ∧ rs=Pause.refusal (issues i.current)

theorem review_iff (i rs) : review i=some rs ↔ Examined i rs := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [review,Examined,Pause.Maturity.distinct,reasons,Bool.and_eq_true,List.all_eq_true,
    imp,bne_iff_ne]
  split
  · next h =>
    rw [and_iff_right h.1,and_iff_right h.2]
    split
    · next h => rw [and_iff_right h,Option.some.injEq,eq_comm]
    · next h => simp [h]
  · next h =>
    exact iff_of_false (by intro k; cases k) (fun k => h ⟨k.1,k.2.1⟩)

theorem cause_iff (i rs r) (h : Examined i rs) :
    r ∈ rs ↔ match r with
      | .request => proper i.current=false
      | .annex => attached i.current=false
      | .late => ¬Call.By i.current.copy.sent.filing (text i).last
          (Pause.Maturity.inquiry i.current).filed := by
  obtain ⟨_,_,_,rfl⟩ := h
  cases r
  · simp [Pause.cause,Pause.why,issues]
  · simp [Pause.cause,Pause.why,issues]
  · rw [Pause.cause,Pause.Scrutiny.time]; rfl

theorem clean_iff (i rs) (h : Examined i rs) :
    rs=[] ↔ proper i.current=true ∧ attached i.current=true ∧
      Call.By i.current.copy.sent.filing (text i).last (Pause.Maturity.inquiry i.current).filed := by
  have late := cause_iff i rs .late h
  obtain ⟨_,_,_,rfl⟩ := h
  rw [Pause.cause] at late
  rw [Pause.narrow]
  simp only [Pause.why,issues,text] at late ⊢
  simp only [Bool.not_eq_false']
  have neg := not_congr late
  rw [←Call.by_iff,Decidable.not_not] at neg
  rw [←Call.by_iff]
  rw [Bool.eq_false_iff]
  exact and_congr_right' (and_congr_right' neg)




def docket (i : File) : Pause.Docket.Case :=
  {Pause.Maturity.docket i.current with others:=i.others}

def period (i : File) : Option Bool :=
  let d := docket i
  if d.duration=0 then some false
  else if inWindow i.current && d.start.through i.cut &&
      (Pause.Docket.assess d).any (fun z => z.1==Pause.Support.yes)
    then some (Pause.running (Pause.Docket.suspension d) i.cut)
    else none

def Timing (i : File) (p : Bool) :=
  let d := docket i
  (d.duration=0 ∧ p=false) ∨
  (d.duration≠0 ∧ inWindow i.current=true ∧ d.start.through i.cut=true ∧
   (∃ n, Pause.Docket.AtIssue d ∧ 0<n ∧
     (∃ s ∈ d.signs, Pause.Docket.Reasonable d s) ∧
     ∃ z, Pause.Docket.account d=some z ∧ z.onDemand=n) ∧
   Pause.running (Pause.Docket.suspension d) i.cut=p)

theorem period_iff (i p) : period i=some p ↔ Timing i p := by
  have k (d : Pause.Docket.Case) :
      (Pause.Docket.assess d).any (fun z => z.1==Pause.Support.yes)=true ↔
      ∃ n, Pause.Docket.assess d=some (.yes,n) := by
    cases Pause.Docket.assess d with
    | none => simp [Option.any]
    | some z => cases z; simp [Option.any]
  by_cases h : (docket i).duration=0
  · simp [Timing,period,h]
  simp only [Timing,period,h,false_and,not_false_eq_true,true_and,false_or,if_false,
    Bool.and_eq_true,k,and_assoc]
  simp only [←Pause.Docket.permissible]
  split
  · next v =>
    simp only [Bool.and_eq_true,k,and_assoc] at v
    simp only [v.1,v.2.1,v.2.2,true_and,Option.some.injEq,and_iff_right h]
  · next v =>
    simp only [Bool.and_eq_true,k,and_assoc] at v
    exact iff_of_false (by intro q;cases q) (fun q => v ⟨q.2.1,q.2.2.1,q.2.2.2.1⟩)

inductive Action where
  | refuse
  | ceased
  | unmet
  | satisfied
  | wait
  | pay (bond : Bond)
  deriving DecidableEq, Repr

structure Finding where
  debt : Option Bond
  defects : List Reason
  held : Bool
  failed : Bool
  action : Action
  deriving DecidableEq, Repr

def decideCall (i : File) (d : Option Bond) (rs : List Reason) (p b : Bool) (n : Nat) :=
  if !rs.isEmpty then Action.refuse
  else if d.isNone then .ceased
  else if b then .unmet
  else if n=0 then .satisfied
  else if p then .wait
  else .pay (obligation i n)

def path (i : File) (u : Words) : Option (Option Bond × List Reason × Bool) := do
  if verified i.current u then
    let d ← standing i
    let rs ← review i
    let p ← period i
    some (d,rs,p)
  else none

def evaluate (i : File) (u : Words) (xs : List Plea) : List Finding :=
  match path i u with
  | none => []
  | some (d,rs,p) =>
    (Autonomy.Pleas.Scope.answer (paper i.current u) xs (room i)).map fun z =>
      ⟨d,rs,p,z.1,decideCall i d rs p z.1 z.2⟩

def pleas (i : File) (w : World) := w.pleas (text i) i.cut
def report (i : File) (u : Words) (w : World) :=
  (w.audit (text i) i.cut, evaluate i u (pleas i w))

def Stock (i : File) : Option Bond → Prop
  | none => Ended i
  | some b => Live i ∧ b=obligation i (i.current.face-received i)

theorem stock_iff (i d) : standing i=some d ↔ Stock i d := by
  cases d
  · exact ended_iff i
  · exact standing_iff ..

def Signed (i : File) (u : Words) :=
  Certificate.Verified (paper i.current u) (text i).parties.guarantor u.marks .yes

theorem path_iff (i u d rs p) : path i u=some (d,rs,p) ↔
    Signed i u ∧ Stock i d ∧ Examined i rs ∧ Timing i p := by
  have v : verified i.current u=true ↔ Signed i u := verified_iff ..
  rw [←v,←stock_iff,←review_iff,←period_iff]
  unfold path
  split <;> simp_all [Option.bind_eq_some,and_assoc]
  constructor
  · rintro ⟨_,a,_,c,_,e,rfl,rfl,rfl⟩; exact ⟨a,c,e⟩
  · rintro ⟨a,c,e⟩; exact ⟨_,a,_,c,_,e,rfl,rfl,rfl⟩



def Failure (u : Words) (xs : List Plea) (b : Bool) :=
  ∃ a : Key → Bool, (∀ k ∈ u.conditions, ∀ p ∈ xs, p.key=k → p.failure.allows (a k)=true) ∧
    (b=true ↔ ∃ k ∈ u.conditions, a k=true)

theorem failure_iff (x u xs due b n) :
    (b,n) ∈ Autonomy.Pleas.Scope.answer (paper x u) xs due ↔
    Failure u xs b ∧ n=(if b then 0 else due) := by
  rw [Autonomy.Pleas.Scope.answer_iff]
  apply and_congr_left'
  unfold Failure
  apply exists_congr
  intro a
  simp only [Autonomy.Pleas.Scope.admissible,Autonomy.Pleas.observed_iff,paper]
  apply and_congr_right'
  rw [←List.any_eq_true]
  exact ⟨fun e => by rw [e],fun e => Bool.eq_iff_iff.mpr e.symm⟩

def Response (i : File) (d : Option Bond) (rs : List Reason) (p b : Bool) : Action → Prop
  | .refuse => rs≠[]
  | .ceased => rs=[] ∧ d=none
  | .unmet => rs=[] ∧ d≠none ∧ b=true
  | .satisfied => rs=[] ∧ d≠none ∧ b=false ∧ room i=0
  | .wait => rs=[] ∧ d≠none ∧ b=false ∧ 0<room i ∧ p=true
  | .pay c => rs=[] ∧ d≠none ∧ b=false ∧ 0<room i ∧ p=false ∧
      c=obligation i (min (i.current.face-received i) (i.current.request.requested-onCall i))

theorem response_iff (i d rs p b r) :
    decideCall i d rs p b (if b then 0 else room i)=r ↔ Response i d rs p b r := by
  cases rs with
  | cons _ _ => cases r <;> simp [decideCall,Response,List.isEmpty]
  | nil =>
    cases d with
    | none => cases r <;> simp [decideCall,Response,List.isEmpty]
    | some d =>
      cases b
      · change decideCall i _ _ _ false (room i)=r ↔ _
        have q : min (i.current.face-received i) (i.current.request.requested-onCall i)=room i := rfl
        cases r <;> cases p <;> simp only [Response,q,decideCall] <;>
          cases room i <;> simp [List.isEmpty]
        exact eq_comm
      · cases r <;> simp [decideCall,Response,List.isEmpty]

def Permitted (i : File) (u : Words) (xs : List Plea) (z : Finding) :=
  Signed i u ∧ Stock i z.debt ∧ Examined i z.defects ∧ Timing i z.held ∧
  Failure u xs z.failed ∧ Response i z.debt z.defects z.held z.failed z.action

theorem evaluate_iff (i u xs z) : z ∈ evaluate i u xs ↔ Permitted i u xs z := by
  obtain ⟨d,rs,p,b,r⟩ := z
  simp only [Permitted,←response_iff]
  have spec : (Signed i u ∧ Stock i d ∧ Examined i rs ∧ Timing i p ∧
      Failure u xs b ∧ decideCall i d rs p b (if b then 0 else room i)=r) ↔
      path i u=some (d,rs,p) ∧ Failure u xs b ∧
      decideCall i d rs p b (if b then 0 else room i)=r := by
    rw [path_iff]; simp only [and_assoc]
  rw [spec]
  unfold evaluate
  cases h : path i u with
  | none => simp
  | some a =>
    obtain ⟨d',rs',p'⟩ := a
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨c,n⟩,m,e⟩
      cases e
      obtain ⟨v,rfl⟩ := (failure_iff ..).mp m
      exact ⟨rfl,v,rfl⟩
    · rintro ⟨e,v,rfl⟩
      cases e
      exact ⟨(b,if b then 0 else room i),(failure_iff ..).mpr ⟨v,rfl⟩,rfl⟩

theorem passes_iff (u xs) : Failure u xs false ↔
    ∀ k ∈ u.conditions, observed xs k false=true := by
  constructor
  · rintro ⟨a,h,v⟩ k m
    have q : a k=false := Bool.eq_false_iff.mpr (fun e => Bool.false_ne_true (v.mpr ⟨k,m,e⟩))
    rw [←q,Autonomy.Pleas.observed_iff]
    exact h k m
  · intro h
    exact ⟨fun _ => false,fun k m => (Autonomy.Pleas.observed_iff ..).mp (h k m),by simp⟩

theorem pay_iff (i u xs c) :
    (∃ z ∈ evaluate i u xs, z.action=.pay c) ↔
    Signed i u ∧ Live i ∧ Examined i [] ∧ Timing i false ∧
    (∀ k ∈ u.conditions, observed xs k false=true) ∧
    onCall i<i.current.request.requested ∧
    c=obligation i (min (i.current.face-received i) (i.current.request.requested-onCall i)) := by
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨s,d,r,t,f,q⟩ := (evaluate_iff ..).mp m
    rw [e,Response] at q
    obtain ⟨a,b,v,n,w,k⟩ := q
    have live : Live i := by
      cases h : z.debt with
      | none => exact False.elim (b h)
      | some _ => rw [h,Stock] at d; exact d.1
    rw [a] at r
    rw [v,passes_iff] at f
    rw [w] at t
    exact ⟨s,live,r,t,f,((at_limit i).2.2.mp n).2,k⟩
  · rintro ⟨s,l,r,t,f,n,k⟩
    refine ⟨⟨some (obligation i (i.current.face-received i)),[],false,false,.pay c⟩,?_,rfl⟩
    exact (evaluate_iff ..).mpr ⟨s,⟨l,rfl⟩,r,t,(passes_iff ..).mpr f,rfl,by simp,rfl,
      (at_limit i).2.2.mpr ⟨l.2.2.1,n⟩,rfl,k⟩

def Defect (i : File) :=
  proper i.current=false ∨ attached i.current=false ∨
  ¬Call.By i.current.copy.sent.filing (text i).last (Pause.Maturity.inquiry i.current).filed

theorem refusal_iff {i u xs z} (m : z ∈ evaluate i u xs) :
    z.action=.refuse ↔ Defect i := by
  obtain ⟨_,_,h,_,_,q⟩ := (evaluate_iff ..).mp m
  have e : z.action=.refuse ↔ z.defects≠[] := by
    rw [←response_iff] at q
    rw [←q,response_iff,Response]
  rw [e,ne_eq,clean_iff i _ h,Defect]
  cases proper i.current <;> cases attached i.current <;> simp




theorem unchanged (i : File) (u v : Words) (xs ys : List Plea)
    (auth : verified i.current u=verified i.current v)
    (same : u.conditions=v.conditions)
    (facts : ∀ k ∈ u.conditions, ∀ b, observed xs k b=observed ys k b) :
    evaluate i u xs=evaluate i v ys := by
  have p : path i u=path i v := by simp only [path,auth]
  have a : Autonomy.Pleas.Scope.answer (paper i.current u) xs (room i) =
      Autonomy.Pleas.Scope.answer (paper i.current v) ys (room i) := by
    have test (d ps b) :
        Autonomy.Pleas.possible .text d (Autonomy.Pleas.Scope.file d ps) b=true ↔
        (b,if b then 0 else room i) ∈ Autonomy.Pleas.Scope.answer d ps (room i) := by
      simp only [Autonomy.Pleas.possible_iff,Autonomy.Pleas.Scope.answer,
        Autonomy.Pleas.results,and_true]
    have eq (b) := (test (paper i.current u) xs b).trans
      ((Autonomy.Pleas.Scope.independent (paper i.current u) (paper i.current v)
        xs ys (room i) b _ same facts).trans (test (paper i.current v) ys b).symm)
    have eq' := funext fun b => Bool.eq_iff_iff.mpr (eq b)
    unfold Autonomy.Pleas.Scope.answer Autonomy.Pleas.resolutions
    exact congrArg (fun f => ([false,true].filter f).map (fun b => (b,if b then 0 else room i))) eq'
  unfold evaluate
  rw [p,a]

theorem all_three (i u w v)
    (facts : ∀ k ∈ Words.conditions u, ∀ b, observed (pleas i w) k b=observed (pleas i v) k b) :
    (report i u w).2=(report i u v).2 :=
  unchanged i u u _ _ rfl rfl facts



def external (i : File) (w : World) := pleas i {w with statements:=[]}

theorem replace_three (i u w v)
    (a : ∀ p ∈ external i w, p.key ∉ Words.conditions u)
    (b : ∀ p ∈ external i v, p.key ∉ Words.conditions u)
    (own : w.statements=v.statements) : (report i u w).2=(report i u v).2 := by
  have split (x) : pleas i x=external i x ++ x.statements := by
    simp only [external,pleas,World.pleas,List.append_nil]
  apply all_three
  intro k m z
  rw [split w,split v,apart _ _ _ a _ m,apart _ _ _ b _ m,own]



theorem cannot_borrow (i u xs ys z)
    (outside : ∀ p ∈ xs, Plea.key p ∉ Words.conditions u)
    (m : z ∈ evaluate i u (xs ++ ys)) :
    (∀ p ∈ xs, Autonomy.Pleas.mayUse .text (paper i.current u) p=false) ∧
    z ∈ evaluate i u ys ∧ (z.action=.refuse ↔ Defect i) := by
  have eq := unchanged i u u (xs ++ ys) ys rfl rfl (apart _ _ _ outside)
  refine ⟨fun p h => Bool.eq_false_iff.mpr (fun e => outside p h
    ((reference_iff i.current u p).2.mp e)),eq ▸ m,refusal_iff m⟩



theorem debt_iff (i u w b) (s : Signed i u) (r : ∃ rs, Examined i rs)
    (t : ∃ p, Timing i p) (f : ∃ a, Failure u (pleas i w) a) :
    (∃ z ∈ (report i u w).2, z.debt=some b) ↔
    Live i ∧ b=obligation i (i.current.face-received i) := by
  constructor
  · rintro ⟨z,m,h⟩
    have a := ((evaluate_iff ..).mp m).2.1
    rwa [h,Stock] at a
  · intro live
    obtain ⟨rs,rs'⟩ := r
    obtain ⟨p,p'⟩ := t
    obtain ⟨a,a'⟩ := f
    let q := decideCall i (some b) rs p a (if a then 0 else room i)
    exact ⟨⟨some b,rs,p,a,q⟩,(evaluate_iff ..).mpr
      ⟨s,live,rs',p',a',(response_iff ..).mp rfl⟩,rfl⟩



theorem consistent (u xs) (ok : Autonomy.Pleas.closed xs=true) : ∃ b, Failure u xs b := by
  obtain ⟨a,h⟩ := (Autonomy.Pleas.closed_iff ..).mp ok
  refine ⟨u.conditions.any a,a,?_,List.any_eq_true⟩
  intro k _ p m e
  rw [←e]
  exact h p m



theorem appearance (i : File) (v : Pause.Scrutiny.Truth) :
    review {i with current:=Pause.Scrutiny.switch v i.current}=review i := by
  unfold review
  rw [Pause.Scrutiny.independent]
  rfl



theorem preserves {i u w z b} (v : World)
    (m : z ∈ (report i u w).2) (d : z.debt=some b)
    (facts : ∀ k ∈ u.conditions, ∀ y, observed (pleas i w) k y=observed (pleas i v) k y) :
    z ∈ (report i u v).2 ∧ b.basis=.guarantee ∧ b.key=(text i).id ∧
    Owes b (text i).parties.guarantor (text i).parties.named .doAct (.money i.currency)
      (i.current.face-received i) ∧
    0<b.units ∧ b.units+received i=i.current.face ∧
    (z.action=.refuse ↔ Defect i) := by
  have k := ((evaluate_iff ..).mp m).2.1
  rw [d,←stock_iff] at k
  obtain ⟨a,c,e,h,n,_⟩ := remaining i b k
  rw [←all_three i u w v facts]
  exact ⟨m,a,c,e,h,n,refusal_iff m⟩




theorem shared (i u w v d rs p) (a : Key → Bool)
    (h : path i u=some (d,rs,p))
    (x : ∀ k ∈ u.conditions, observed (pleas i w) k (a k)=true)
    (y : ∀ k ∈ u.conditions, observed (pleas i v) k (a k)=true) :
    ∃ z, z ∈ (report i u w).2 ∧ z ∈ (report i u v).2 ∧ z.debt=d ∧
      z.defects=rs ∧ z.held=p ∧ z.failed=u.conditions.any a := by
  obtain ⟨s,c,r,t⟩ := (path_iff ..).mp h
  let b := u.conditions.any a
  let z : Finding := ⟨d,rs,p,b,decideCall i d rs p b (if b then 0 else room i)⟩
  have one (world : World) (ok : ∀ k ∈ u.conditions, observed (pleas i world) k (a k)=true) :
      z ∈ (report i u world).2 := by
    apply (evaluate_iff ..).mpr
    exact ⟨s,c,r,t,⟨a,fun k m => (Autonomy.Pleas.observed_iff ..).mp (ok k m),
      List.any_eq_true⟩,(response_iff ..).mp rfl⟩
  exact ⟨z,one w x,one v y,rfl,rfl,rfl,rfl⟩

end Dogma.Guarantee.ExternalThree
