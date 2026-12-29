import Dogma.ByNameAmount
import Dogma.InsuranceBatchFacts



set_option autoImplicit false
namespace Dogma.Personal.Team.OpenTranches.Named
open Book Book.Account
open Dogma.Cession.Policy.Insurance.Batch (Perm)
theorem reindex {a b : List Part} (h : Perm a b) (f : Part → Nat) : sum f a=sum f b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sum,ih]
  | swap => simp only [sum,Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j
private theorem consKey (k : Key) (l) :
    EventKeys.Unique (k::l) ↔ k ∉ l ∧ EventKeys.Unique l := by
  constructor
  · intro h; cases h with | add x y => exact ⟨x,y⟩
  · exact fun h => .add h.1 h.2
theorem distinct {a b : List Key} (h : Perm a b) :
    EventKeys.Unique a ↔ EventKeys.Unique b := by
  induction h with
  | nil => rfl
  | cons x g ih => simp only [consKey,g.mem x,ih]
  | swap x y xs =>
    simp only [consKey,List.mem_cons,not_or]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨Ne.symm a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨Ne.symm a,c⟩,b,d⟩⟩
  | trans _ _ i j => exact i.trans j
theorem empty {a b : List Part} (h : Perm a b) : a=[] ↔ b=[] := by
  induction h with
  | nil => rfl
  | cons => simp
  | swap => simp
  | trans _ _ i j => exact i.trans j
def edit (c : File) (ys : List Part) (zs : List Sign) (chosen : Option Form) : File :=
  {c with v:={c.v with parts:=ys},signs:=zs,force:=chosen}
def Authenticated (c : File) :=
  Current c.v c.signs c.start c.force ∧
    ∀ x ∈ c.signs, x.time.through c.start=true → ∀ e ∈ c.lines,
      e.time.through c.stop=true → x.uid≠e.uid
variable {c : File} {ys : List Part} {zs : List Sign} {choice : Option Form}
theorem layout {v : Form} (h : Perm v.parts ys) :
    Layout v ↔ Layout {v with parts:=ys} := by
  simp only [Layout,reindex h,empty h,distinct (h.map Part.who),
    (h.map Part.who).mem,h.mem]
theorem sameMode {v : Form} (h : Perm v.parts ys) (r : Rule) :
    Mode v r ↔ Mode {v with parts:=ys} r := by
  cases r <;> simp only [Mode,h.mem]
theorem sameLedger {v : Form} (h : Perm v.parts ys) :
    Perm (ledger v).parts (ledger {v with parts:=ys}).parts := by
  unfold ledger gap
  simp only [reindex h]
  split
  · exact h
  · exact .cons _ h
theorem headLedger (v) : (ledger v).header=v.header := by unfold ledger; split <;> rfl
theorem applicable (h : Perm c.v.parts ys) (o r e) :
    Recorded o c r e ↔ Recorded o (edit c ys zs choice) r e := by
  simp only [Recorded,Posted,edit,headLedger,(sameLedger h).mem]
theorem sameSheet (h : Perm c.v.parts ys) (r e) :
    Allocation.Correct (ledger c.v) r c.sheet e ↔
    Allocation.Correct (ledger (edit c ys zs choice).v) r (edit c ys zs choice).sheet e := by
  simp only [Allocation.Correct,edit,headLedger,(sameLedger h).mem]
theorem side (h : Perm c.v.parts ys) (auth : Authenticated (edit c ys zs choice))
    {o r} (k : Basis o c r) : Basis o (edit c ys zs choice) r := by
  refine ⟨auth.1,(layout h).mp k.layout,(sameMode h r).mp k.mode,?_,?_,?_⟩
  · obtain ⟨b,u,m,t,_,z⟩ := k.dated
    exact ⟨b,u,m,t,auth.2,fun e a => (applicable h o r e).mp (z e a)⟩
  · exact fun e a => (sameSheet h r e).mp (k.correct e a)
  · exact fun z a => k.bounded z (((sameLedger h).mem z).mpr a)
theorem translate (o ask n) (h : Perm c.v.parts ys)
    (auth : Authenticated (edit c ys zs choice)) (k : run o c ask=some n) :
    run o (edit c ys zs choice) ask=some n := by
  obtain ⟨r,f,a,rfl⟩ := (capacity_iff ..).mp k
  exact (capacity_iff ..).mpr ⟨r,side h auth f,a,reindex (sameLedger h) _⟩
theorem back {α : Type} {a b : List α} (h : Perm a b) : Perm b a := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y xs => exact .swap y x xs
  | trans _ _ i j => exact .trans j i
theorem same (o ask) (h : Perm c.v.parts ys) (old : Authenticated c)
    (current : Authenticated (edit c ys zs choice)) :
    run o c ask=run o (edit c ys zs choice) ask := by
  have j (n) (p : run o (edit c ys zs choice) ask=some n) : run o c ask=some n :=
    translate (c:=edit c ys zs choice) (ys:=c.v.parts) (zs:=c.signs) (choice:=c.force) o ask n (back h) old p
  cases e : run o c ask with
  | some n => exact (translate o ask n h current e).symm
  | none =>
    cases a : run o (edit c ys zs choice) ask with
    | none => rfl
    | some n => exact e.symm.trans (j n a)
end Dogma.Personal.Team.OpenTranches.Named
