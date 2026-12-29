import Dogma.ChattelRivals


set_option autoImplicit false
namespace Dogma.Redress.Chattel.Lawsuit

inductive Among where | potential | everyone deriving DecidableEq, Repr

def pool (a : Among) (xs : List Claim) :=
  match a with
  | .potential => candidates xs
  | .everyone => xs

def pick (a : Among) (k : ProofState) (xs : List Claim) : Option (Claim × Why) :=
  match candidates xs with
  | [x] => some (x,.creation)
  | _ => if k = ProofState.impossible then
      match filedFirst (pool a xs) with
      | [y] => some (y,.suit)
      | _ => none
    else none

def Winner (a : Among) (k : ProofState) (xs : List Claim) (x : Claim) : Why → Prop
  | .creation => candidates xs=[x]
  | .suit => ¬single (candidates xs) ∧ k=.impossible ∧ filedFirst (pool a xs)=[x]

theorem picked (a k xs x w) : pick a k xs=some (x,w) ↔ Winner a k xs x w := by
  cases h : candidates xs with
  | nil =>
    cases k <;> cases w <;> simp [pick,h,Winner,single] <;>
      cases filedFirst (pool a xs) with
      | nil => simp
      | cons y ys => cases ys <;> simp
  | cons y ys =>
    cases ys with
    | nil => cases w <;> simp [pick,h,Winner,single]
    | cons z zs =>
      cases k <;> cases w <;> simp [pick,h,Winner,single] <;>
        cases filedFirst (pool a xs) with
        | nil => simp
        | cons b bs => cases bs <;> simp

def decideFor (a : Among) (r : Circle) (m : Timeliness) (v : Control) (k : ProofState)
    (f : File) (xs : List Claim) (x : Claim) (h : Holding) (q : Request) :=
  if xs.all (calendar r f) && regular f xs && (xs.filter (live f)).all (dateAllowed m f) &&
      q.suit.due == x.due && reachable v h && q.safeguarded && q.suit.obligation == x.debt &&
      q.terms == x.terms && Nature.accepts ⟨.permission,.lastResort⟩ q.suit f.cut .seizure &&
      decide (x ∈ xs) && live f x then
      (pick a k (field r f xs)).bind fun z => if z.1=x then some z.2 else none
  else none

theorem preserves (r m v k f xs x h q) :
    decideFor .potential r m v k f xs x h q = contest r m v k f xs x h q := rfl

theorem result (a r m v k f xs x h q w) :
    decideFor a r m v k f xs x h q = some w ↔
    (∀ y ∈ xs, calendar r f y = true) ∧
    Many.Distinct (xs.map (fun y => y.debt.key)) ∧ (∀ y ∈ xs, dates f y=true) ∧
    (∀ y ∈ xs, Right f y → dateAllowed m f y=true) ∧ q.suit.due=x.due ∧
    reachable v h=true ∧ q.safeguarded=true ∧ q.suit.obligation=x.debt ∧ q.terms=x.terms ∧
    Nature.accepts ⟨.permission,.lastResort⟩ q.suit f.cut .seizure=true ∧
    x ∈ xs ∧ Right f x ∧ Winner a k (field r f xs) x w := by
  have gate (b : Bool) (z : Option Why) : (if b then z else none)=some w ↔ b=true ∧ z=some w := by
    cases b <;> simp
  have found (p : Option (Claim × Why)) :
      (p.bind fun z => if z.1=x then some z.2 else none)=some w ↔ p=some (x,w) := by
    cases p with
    | none => simp
    | some e => cases e; simp
  unfold decideFor
  rw [gate,found,picked]
  simp [regular,Many.distinct_iff,List.all_eq_true,List.mem_filter,live_iff,and_assoc]

theorem oneWinner {a r m v k f xs x y h g q s w u}
    (left : decideFor a r m v k f xs x h q = some w)
    (right : decideFor a r m v k f xs y g s = some u) : x=y ∧ w=u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,one⟩ := (result ..).mp left
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,two⟩ := (result ..).mp right
  rw [← picked] at one two
  exact Prod.mk.inj (Option.some.inj (one.symm.trans two))

open Trials
def seven := machine 7 81 5 8 (some ⟨9,1⟩)
def eight := machine 8 81 7 8 (some ⟨9,0⟩)
def ask (p : Among) (c : Circle) (x : Claim) (k:=ProofState.impossible) :=
  decideFor p c .mature .direct k f [a,seven,eight] x .debtor (req x)

theorem three :
    candidates [a,seven,eight]=[a,seven] ∧
    ask .potential .existing seven=some .suit ∧ ask .potential .existing eight=none ∧
    ask .everyone .existing seven=none ∧ ask .everyone .existing eight=some .suit ∧
    ask .potential .breached seven=some .suit ∧ ask .everyone .breached eight=some .suit ∧
    ask .everyone .existing eight .pending=none ∧
    decideFor .everyone .existing .mature .direct .impossible f [a,eight] a .debtor (req a)
      =some .creation := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.Lawsuit
