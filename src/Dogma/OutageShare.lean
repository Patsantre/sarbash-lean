import Dogma.EstimateScope



set_option autoImplicit false
namespace Dogma.Injury.Estimate.Outage.Share

def bottom (x : Client) := if x.breakdown==Evidence.yes then x.margin else 0
def top (x : Client) := if x.breakdown==Evidence.no then 0 else x.margin
def low : List Client → Nat
  | [] => 0
  | c::cs => bottom c+low cs
def high : List Client → Nat
  | [] => 0
  | c::cs => top c+high cs

def admits (c : Client) (k : Nat) : Prop :=
  match c.breakdown with
  | .yes => k=c.margin
  | .no => k=0
  | .unknown => k≤c.margin
  | .conflict => False

inductive Parts : List Client → Nat → Prop
  | nil : Parts [] 0
  | add {c cs n k} : admits c k → Parts cs n → Parts (c::cs) (k+n)

theorem edges (c k) : admits c k ↔
    c.breakdown≠.conflict ∧ bottom c≤k ∧ k≤top c := by
  cases e : c.breakdown <;> simp [admits,e,bottom,top] <;> omega

theorem extremes (cs) : low cs≤high cs ∧ high cs≤margin cs := by
  induction cs with
  | nil => simp [low,high,margin]
  | cons c cs ih =>
    cases e : c.breakdown <;> simp [low,high,bottom,top,margin,e] <;> omega

theorem interval (cs n) : Parts cs n ↔
    (∀ c ∈ cs, c.breakdown≠.conflict) ∧ low cs≤n ∧ n≤high cs := by
  induction cs generalizing n with
  | nil =>
    simp [low,high]
    exact ⟨fun h => by cases h;rfl,fun h => by subst n;exact .nil⟩
  | cons c cs ih =>
    simp only [List.forall_mem_cons,low,high]
    constructor
    · intro h
      cases h with
      | add a b =>
        obtain ⟨p,u,x⟩ := (edges ..).mp a
        obtain ⟨w,y,z⟩ := (ih ..).mp b
        exact ⟨⟨p,w⟩,by omega,by omega⟩
    · rintro ⟨⟨p,w⟩,a,b⟩
      have hl := (extremes cs).1
      have ht : bottom c≤top c := by
        cases e : c.breakdown <;> simp [bottom,top,e]
      let k := min (top c) (n-low cs)
      have lo : bottom c≤k := by simp only [k];omega
      have hi : k≤top c := Nat.min_le_left _ _
      have t : k+low cs≤n := by simp only [k];omega
      have r : n-k≤high cs := by simp only [k];omega
      have m := Parts.add ((edges ..).mpr ⟨p,lo,hi⟩)
        ((ih (n-k)).mpr ⟨w,by omega,r⟩)
      rwa [show k+(n-k)=n by omega] at m

theorem contains (cs x) (h : Allocation cs x) : Parts cs x.failure := by
  induction h with
  | empty => exact .nil
  | @outage c cs x y _ ih =>
    have w : admits c c.margin := by
      cases e : c.breakdown <;> simp [admits,e,Evidence.allows] at *
    simp only [Nat.add_comm x.failure]
    exact .add w ih
  | @rival c cs x y _ ih =>
    have w : admits c 0 := by
      cases e : c.breakdown <;> simp [admits,e,Evidence.allows] at *
    simpa using Parts.add w ih

inductive Rule where | clients | divisible deriving DecidableEq, Repr

def compatible (r : Rule) (cs : List Client) (n : Nat) :=
  match r with
  | .clients => (alternatives cs).any fun s => s.failure==n
  | .divisible => Many.distinct (cs.map Client.who) &&
    cs.all (fun c => c.breakdown != Evidence.conflict) && decide (0<n ∧ low cs≤n ∧ n≤high cs)

theorem divisible (cs n) : compatible .divisible cs n=true ↔
    Many.Distinct (cs.map Client.who) ∧ Parts cs n ∧ 0<n := by
  simp only [compatible,Bool.and_eq_true,Many.distinct_iff,List.all_eq_true,bne_iff_ne,
    decide_eq_true_eq,interval,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,d,e,c⟩,fun ⟨a,b,d,e,c⟩ => ⟨a,b,c,d,e⟩⟩

theorem fallback (cs n) (h : compatible .clients cs n=true) :
    compatible .divisible cs n=true := by
  obtain ⟨s,m,k⟩ := List.any_eq_true.mp h
  obtain ⟨d,u,p⟩ := (loss ..).mp m
  rw [← (beq_iff_eq ..).mp k]
  exact (divisible ..).mpr ⟨d,contains _ _ u,p⟩
end Dogma.Injury.Estimate.Outage.Share
