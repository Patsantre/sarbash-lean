import Dogma.DemandTimeline
import Dogma.InternalMoney


set_option autoImplicit false
namespace Dogma.Plural.Passive.Collection
open JointDuty

def mode (b : Debt) :=
  determined b.file .payers b.why && b.file.group.holders.others.isEmpty

def whole (b : Debt) (e : Step) :=
  !b.why.indivisible || paid b e==0 || paid b e==b.file.face

def admissible (b : Debt) (t : Moment) (es : List Step) :=
  mode b && Trace.ordered es && (Trace.snapshot es b.file.deal t).all (whole b)

def Valid (b : Debt) (t : Moment) (es : List Step) :=
  Frame b.file ∧ (∃ p∈b.file.group.payers.ids,∃ q∈b.file.group.payers.ids,p≠q) ∧
    Supported b.why ∧ b.file.group.holders.others=[] ∧ Trace.Admissible es ∧
    ∀ e∈Trace.snapshot es b.file.deal t, b.why.indivisible=true → 0<paid b e →
      paid b e=b.file.face

theorem admitted (b t es) :
    admissible b t es=true ↔ Valid b t es := by
  have empty (xs : List Person) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  have e (x : Step) : whole b x=true ↔ (b.why.indivisible=true → 0<paid b x →
      paid b x=b.file.face) := by
    cases h : b.why.indivisible <;> cases k : paid b x <;> simp [whole,h,k]
  simp [admissible,mode,determined_iff,File.side,empty,Trace.ordered_iff,
    List.all_eq_true,e,Valid,and_assoc]

def get (b : Debt) (t : Moment) (es : List Step) :=
  if admissible b t es then some (process b (start b) (Trace.snapshot es b.file.deal t))
  else none

def ask (b : Debt) (t : Moment) (es : List Step) (fromHolder : Person)
    (targets : List Person) (n : Nat) :=
  (get b t es).map fun z =>
    b.file.group.holders.member fromHolder && !targets.isEmpty &&
    Many.distinct targets && targets.all b.file.group.payers.member &&
    tryPart b.why b.file.face z.due n

theorem filed (b t es k ps n) :
    ask b t es k ps n=some true ↔ Valid b t es ∧ k∈b.file.group.holders.ids ∧
      ps≠[] ∧ Many.Distinct ps ∧ (∀ p∈ps, p∈b.file.group.payers.ids) ∧
      0<n ∧ received b (Trace.snapshot es b.file.deal t)+n≤b.file.face ∧
      (b.why.indivisible=false ∨ n=b.file.face) := by
  have emp (xs : List Person) : (!xs.isEmpty)=true ↔ xs≠[] := by
    cases xs <;> simp [List.isEmpty]
  cases h : admissible b t es
  · simp [ask,get,←admitted,h]
  simp [ask,get,h,if_true,Option.map,Option.some.injEq,Bool.and_eq_true,
    ←admitted,emp,Many.distinct_iff,List.all_eq_true,Parties.member_iff,
    tryPart_iff,(never_more ..).2,true_and,and_assoc]
  intros
  omega

theorem everybody {b t es k n} (ok : Valid b t es)
    (holder : k∈b.file.group.holders.ids) (p : Person) (debtor : p∈b.file.group.payers.ids) :
    ask b t es k [p] n=some true ↔ 0<n ∧
    received b (Trace.snapshot es b.file.deal t)+n≤b.file.face ∧
    (b.why.indivisible=false ∨ n=b.file.face) := by
  simp [filed,ok,holder,debtor,←Many.distinct_iff,Many.distinct]

theorem divisible (b t es) (v : b.why.indivisible=false) :
    get b t es=report b t es := by
  simp [get,admissible,mode,whole,report,ready,v]

theorem available {b : Debt} (t es k ps n) (v : b.why.indivisible=false)
    (p : k∈b.file.group.holders.ids) :
    ask b t es k ps n=request b t es ps n := by
  simp [ask,divisible _ _ _ v,request,demand,tryPart,v,Parties.member_iff,p]
  unfold report
  split
  · rename_i g
    have f := (Bool.and_eq_true ..).mp g |>.1
    simp [f,(Parties.member_iff ..).mpr p]
  rfl

theorem bounded {b t es z} (h : get b t es=some z) :
    z.due+sum z.credits=b.file.face ∧
    sum z.credits+z.excess=received b (Trace.snapshot es b.file.deal t) := by
  unfold get at h
  split at h
  · cases h
    have a := conserved b (Trace.snapshot es b.file.deal t) (start b)
    simpa [start,sum] using a.2
  contradiction

theorem atHome {b : Debt} (z : Book) (xs ys : List Step) (p q : Person) (t s : Moment)
    (e : Step) (h : Frame b.file)
    (inside : 0<ShareBack.contribution b.file p q t s e) :
    process b z (xs++e::ys)=process b z (xs++ys) := by
  simp only [split_run,process,applyOne,ShareBack.no_double b p q t s e h inside]
theorem exactRemainder {b t es k} (ok : Valid b t es)
    (holder : k∈b.file.group.holders.ids) (p : Person) (debtor : p∈b.file.group.payers.ids) :
    let rest := b.file.face - received b (Trace.snapshot es b.file.deal t)
    (0<rest ↔ ask b t es k [p] rest=some true) ∧
      ∀ n, ask b t es k [p] n=some true → n≤rest := by
  have h (xs : List Step) (g : ∀ e∈xs, 0<paid b e → paid b e=b.file.face) :
      received b xs=0 ∨ b.file.face≤received b xs := by
    induction xs with
    | nil => exact Or.inl rfl
    | cons e xs ih =>
      have r := ih (fun x i => g x (List.mem_cons_of_mem _ i))
      rw [received]
      by_cases y : 0<paid b e
      · rw [g e (by simp) y]; omega
      omega
  dsimp only
  constructor
  · rw [everybody ok holder p debtor]
    constructor
    · intro n
      refine ⟨n,by omega,?_⟩
      cases w : b.why.indivisible
      · exact Or.inl rfl
      have j := h (Trace.snapshot es b.file.deal t)
        (fun e i => ok.2.2.2.2.2 e i w)
      right;omega
    exact fun a => a.1
  · intro n r
    obtain ⟨_,s,_⟩ := (everybody ok holder p debtor).mp r
    omega
end Dogma.Plural.Passive.Collection
