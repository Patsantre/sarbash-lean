import Dogma.OffsetOngoing
import Dogma.Accelerate
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Offset.Register.Audit.Dates

structure Grounds where
  trade : Early.Scope
  setting : Key → Option Early.Setting
  statute : Key → Option (Bond × Term)


  defer : Bool := false



def Grounds.special (g : Grounds) (b : Bond) (t : Term) :=
  g.statute b.key == some (b,t)

theorem Grounds.forRight (g b t) :
    Grounds.special g b t=true ↔ g.statute b.key=some (b,t) := by simp [Grounds.special]

theorem Grounds.singleRight (g a b t u) (sa : Grounds.special g a t=true)
    (sb : Grounds.special g b u=true) (i : a.key=b.key) : a=b ∧ t=u := by
  rw [Grounds.forRight,i] at sa
  rw [Grounds.forRight] at sb
  exact Prod.mk.inj (Option.some.inj (sa.symm.trans sb))

inductive Defect where
  | missing | anotherDebt | incompatible | passive | active | mismatch
  deriving Repr, DecidableEq

def faults (g : Grounds) (f : Hearing.File) : List Defect :=
  let a := f.d.active
  let b := f.d.passive
  let s := if f.canPrepay=b.permittedEarly then [] else [Defect.mismatch]
  let v := if a.permittedEarly=g.special a.b a.term then s else .active::s
  match g.setting b.b.key with
  | none => if g.defer && !b.permittedEarly then v else .missing::v
  | some x =>
    if x.claim≠b.b then .anotherDebt::v
    else if Early.right g.trade .illustration x=.clash then .incompatible::v
    else if b.permittedEarly=(Early.right g.trade .illustration x==.yes)
    then v else .passive::v

def Sound (g : Grounds) (f : Hearing.File) :=
  f.canPrepay=f.d.passive.permittedEarly ∧
  f.d.active.permittedEarly=g.special f.d.active.b f.d.active.term ∧
  ((g.defer=true ∧ g.setting f.d.passive.b.key=none ∧ f.d.passive.permittedEarly=false) ∨
   ∃ x, g.setting f.d.passive.b.key=some x ∧ x.claim=f.d.passive.b ∧
    Early.right g.trade .illustration x≠.clash ∧
    (f.d.passive.permittedEarly=true ↔ Early.right g.trade .illustration x=.yes))

theorem faults_iff (g f) : faults g f=[] ↔ Sound g f := by
  unfold faults Sound
  dsimp only
  cases g.setting f.d.passive.b.key with
  | none =>
    cases g.defer <;> cases f.d.passive.permittedEarly <;> cases f.canPrepay <;>
      by_cases c : f.d.active.permittedEarly=g.special f.d.active.b f.d.active.term <;>
      simp [c]
  | some a =>
    cases sig : Early.right g.trade .illustration a <;>
      by_cases b : a.claim=f.d.passive.b <;>
      by_cases c : f.d.active.permittedEarly=g.special f.d.active.b f.d.active.term <;>
      cases k : f.canPrepay <;> cases d : f.d.passive.permittedEarly <;>
      simp [sig,b,c,k,d]

theorem ruleKnown (g f) (ok : Sound g f) (h : f.d.passive.permittedEarly=true) :
    ∃ x, g.setting f.d.passive.b.key=some x ∧ x.claim=f.d.passive.b ∧
      Early.right g.trade .illustration x=.yes := by
  rcases ok.2.2 with ⟨_,_,n⟩|⟨x,k,d,_,r⟩
  · simp [n] at h
  exact ⟨x,k,d,r.mp h⟩

theorem source (g f) (ok : Sound g f) (k : g.defer=false ∨ g.setting f.d.passive.b.key≠none) :
    ∃ x, g.setting f.d.passive.b.key=some x ∧
      EarlyOffset.pair g.trade x (g.special f.d.active.b f.d.active.term) f.d=some f.d ∧
      (f.canPrepay=true ↔ ¬Early.Grounded (Early.business g.trade x) x false ∧
        (Early.business g.trade x=false ∨ Early.Grounded (Early.business g.trade x) x true)) := by
  obtain ⟨a,b,l⟩ := ok
  rcases l with ⟨w,m,_⟩|⟨x,c,d,h,q⟩
  · simp [w,m] at k
  refine ⟨x,c,?_,?_⟩
  · have val : (Early.right g.trade .illustration x==.yes)=f.d.passive.permittedEarly := by
      apply Bool.eq_iff_iff.mpr
      simpa using q.symm
    simp [EarlyOffset.pair,d,h,val,←b]
  · rw [a,q,Early.right,(Early.decision_iff ..).1]
    simp [Early.Permit]



def reported (g : Grounds) (c : Copy) (who : Person) (f : Hearing.File) : List Defect :=
  if who=c.text.toParty then faults g f else
    if f.canPrepay=f.d.passive.permittedEarly then [] else [.mismatch]

theorem reported_iff (g c who f) : reported g c who f=[] ↔
    f.canPrepay=f.d.passive.permittedEarly ∧ (who=c.text.toParty → Sound g f) := by
  by_cases h : who=c.text.toParty
  · simp [reported,h,faults_iff]
    exact fun u => u.1
  simp [reported,h]

def check (g : Grounds) (r : Registry) (e : Event) : List Defect :=
  match e.what with
  | .payment _ => []
  | .delivery k who =>
    match r.copies k with
    | none => []
    | some c =>
      match r.acts c.act with
      | none => []
      | some f => reported g c who f

def Fit (g : Grounds) (r : Registry) (e : Event) :=
  ∀ k who c f, e.what=.delivery k who → r.copies k=some c → r.acts c.act=some f →
    f.canPrepay=f.d.passive.permittedEarly ∧ (who=c.text.toParty → Sound g f)

theorem check_iff (g r e) : check g r e=[] ↔ Fit g r e := by
  constructor
  · intro h k who c f type paper act
    simpa [check,type,paper,act,reported_iff] using h
  intro ok
  cases d : e.what with
  | payment => simp [check,d]
  | delivery k who =>
    cases a : r.copies k with
    | none => simp [check,d,a]
    | some c =>
      cases b : r.acts c.act with
      | none => simp [check,d,a,b]
      | some f => simpa [check,d,a,b,reported_iff] using ok _ _ _ _ d a b

def discrepancies (g : Grounds) (r : Registry) (es : List Event) :=
  es.bind fun e => (check g r e).map (fun d => (e.uid,d))

theorem problems (g r es i d) :
    (i,d) ∈ discrepancies g r es ↔ ∃ e ∈ es, e.uid=i ∧ d ∈ check g r e := by
  simp only [discrepancies,Joint.collect,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨e,h,_,m,id,rfl⟩ => ⟨e,h,id,m⟩,fun ⟨e,h,k,m⟩ => ⟨e,h,d,m,k,rfl⟩⟩

theorem clear (g r es) :
    discrepancies g r es=[] ↔ ∀ e ∈ es, Fit g r e := by
  induction es with
  | nil => simp [discrepancies]
  | cons e es h =>
    change (List.map _ (check g r e) ++ discrepancies g r es=[] ↔ _)
    have eq := (check_iff g r e).symm
    rw [List.forall_mem_cons,eq]
    cases check g r e <;> simp [h]
end Dogma.Offset.Register.Audit.Dates
