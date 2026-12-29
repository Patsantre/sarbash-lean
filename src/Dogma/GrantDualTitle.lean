import Dogma.SoloGrantTitle




set_option autoImplicit false
namespace Dogma.GrantDualTitle
open SoloGrant Origin

structure Text where
  first : Record
  second : Record
  deriving Repr, DecidableEq

structure File where
  text : Text
  archive : List Text
  parties : Assembly
  signed : Moment
  owner : Person
  items : List Presentation
  complete : Bool
  deriving Repr, DecidableEq


def selected (f : File) :=
  f.archive.filter fun w =>
    w.first.version == f.parties.draft || w.second.version == f.parties.draft


def view (f : File) (t : Moment) (side : Text → Record) : Case :=
  ⟨side f.text, (selected f).map side, f.parties, f.signed, f.owner, f.items, t, f.complete⟩

def formed (f : File) (t : Moment) (k l : Key) :=
  selected f == [f.text] &&
  f.text.first.task.deal == f.text.second.task.deal &&
  f.text.first.task.source == f.text.second.task.source &&
  f.text.first.task.creditor == f.text.second.task.creditor &&
  f.text.first.task.key != f.text.second.task.key && k != l &&
  properly (view f t Text.first) k && properly (view f t Text.second) l

def Term (f : File) (r : Record) (k : Key) : Prop :=
  r.version = f.parties.draft ∧
  CanChange ⟨.bilateral f.parties,false,false,0⟩ r.task ∧
  r.task.basis = .agreement ∧ f.owner = r.task.debtor ∧
  r.task.conduct = .doAct ∧ r.task.object = .thing k ∧ r.task.units = 1

structure Signed (f : File) (t : Moment) (k l : Key) : Prop where
  unique : selected f = [f.text]
  deal : f.text.first.task.deal = f.text.second.task.deal
  source : f.text.first.task.source = f.text.second.task.source
  creditor : f.text.first.task.creditor = f.text.second.task.creditor
  keys : f.text.first.task.key ≠ f.text.second.task.key
  objects : k ≠ l
  complete : f.complete = true
  reached : f.signed.through t = true
  first : Term f f.text.first k
  second : Term f f.text.second l

theorem projection (f t side k) (h : selected f = [f.text]) :
    Granted (view f t side) k ↔
    f.complete = true ∧ f.signed.through t = true ∧ Term f (side f.text) k := by
  simp only [Granted,view,obligation,texts,h,List.map_cons,List.map_nil]
  by_cases v : (side f.text).version = f.parties.draft
  · simp [Term,v,List.filter,CanChange,and_assoc]
    intro _ _ dif _ _ _ _
    exact ⟨fun a => a.2.2, fun a => ⟨by rw [a.2.2.2]; decide, dif, a⟩⟩
  · have off : ((side f.text).version == f.parties.draft) = false := by simp [v]
    simp [Term,v,List.filter,off]

theorem formed_iff (f t k l) : formed f t k l = true ↔ Signed f t k l := by
  simp only [formed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,grant_iff,and_assoc]
  constructor
  · rintro ⟨u,d,s,c,b,o,p,q⟩
    obtain ⟨a,j,x⟩ := (projection _ _ _ _ u).mp p
    exact ⟨u,d,s,c,b,o,a,j,x,((projection _ _ _ _ u).mp q).2.2⟩
  · intro a
    exact ⟨a.unique,a.deal,a.source,a.creditor,a.keys,a.objects,
      (projection _ _ _ _ a.unique).mpr ⟨a.complete,a.reached,a.first⟩,
      (projection _ _ _ _ a.unique).mpr ⟨a.complete,a.reached,a.second⟩⟩

theorem oneText {f g : File} {s t k l m n}
    (p : Signed f s k l) (q : Signed g t m n)
    (book : f.archive = g.archive) (number : f.parties.draft = g.parties.draft) :
    f.text = g.text := by
  have a := p.unique
  unfold selected at a
  rw [book,number] at a
  exact (List.cons.inj (a.symm.trans q.unique)).1

def creates (f : File) (t : Moment) (k l : Key) (b : Bond) :=
  formed f t k l &&
    (SoloGrant.creates (view f t Text.first) b || SoloGrant.creates (view f t Text.second) b)

theorem exactly {f t k l} (h : Signed f t k l) (b : Bond) :
    creates f t k l b = true ↔ b = f.text.first.task ∨ b = f.text.second.task := by
  have a := (projection f t Text.first k h.unique).mpr ⟨h.complete,h.reached,h.first⟩
  have c := (projection f t Text.second l h.unique).mpr ⟨h.complete,h.reached,h.second⟩
  simp only [creates,(formed_iff ..).mpr h,Bool.true_and,Bool.or_eq_true,sole a,sole c]
  rfl

theorem noPrice {f t k l b} (h : creates f t k l b = true) (currency : Key) :
    b.object ≠ .money currency := by
  have a := (formed_iff ..).mp (Bool.and_eq_true _ _ |>.mp h).1
  rcases (exactly a b).mp h with rfl|rfl
  · rw [a.first.2.2.2.2.2.1]
    exact fun e => Object.noConfusion e
  · rw [a.second.2.2.2.2.2.1]
    exact fun e => Object.noConfusion e

end Dogma.GrantDualTitle
