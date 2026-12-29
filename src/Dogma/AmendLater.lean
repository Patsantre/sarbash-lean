import Dogma.AmendRetention



set_option autoImplicit false
namespace Dogma.Personal.Amend.Chain.Later
inductive View where | final | beforeNext deriving Repr, DecidableEq

def validUntil (day : Nat) (a : Approval) :=
  decide (a.item.received<day ∧ a.item.coversFrom<day)
def trim (x y : Edit) :=
  {x with consents:=x.consents.filter (validUntil y.proposal.day)}
def earlierOnly : List Edit → List Edit
  | [] => []
  | x::xs => (match xs with | [] => x | y::_ => trim x y)::earlierOnly xs

theorem eligible (f x y) :
    assents x.proposal f.cut f.known (letters f (trim x y))=true ↔
    ∃ a∈x.consents, a.item.key=x.proposal.key ∧ a.item.received≤f.known ∧
      a.item.coversFrom≤f.cut ∧ a.item.received<y.proposal.day ∧
      a.item.coversFrom<y.proposal.day := by
  rw [specific_iff]
  constructor
  · rintro ⟨u,m,k,b,r⟩
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,q⟩ := List.mem_filter.mp h
    exact ⟨a,p,k,b,r,of_decide_eq_true q⟩
  rintro ⟨a,m,k,b,r,w⟩
  exact ⟨_,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨m,decide_eq_true w⟩,rfl⟩,k,b,r⟩

def alternative (v : View) (xs : List Edit) :=
  match v with
  | .final => xs
  | .beforeNext => earlierOnly xs
def inspect (m : View) (v : Scope) (f : File) (xs : List Edit) :=
  (run v f xs).bind fun _ => run v f (alternative m xs)

theorem admittedBoth (m v f xs t) : inspect m v f xs=some t ↔
    (∃ z, run v f xs=some z) ∧ run v f (alternative m xs)=some t := by
  cases h : run v f xs <;> simp [inspect,h]

theorem inspected (v f xs) : inspect .final v f xs=run v f xs := by
  cases h : run v f xs <;> simp [inspect,h,alternative]

def Before : List Edit → Prop
  | [] => True
  | x::xs => (∀ y, xs.head?=some y → ∀ a∈x.consents, validUntil y.proposal.day a=true) ∧ Before xs

theorem unchanged (xs) (h : Before xs) : earlierOnly xs=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [earlierOnly,ih h.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have j := h.1 y rfl
      have k : x.consents.filter (validUntil y.proposal.day)=x.consents := by
        generalize x.consents=as at j ⊢
        induction as with
        | nil => rfl
        | cons a as ih =>
          have l := j a (by simp)
          simp only [List.filter,l,if_true,ih (fun u m => j u (List.mem_cons_of_mem _ m))]
      simp [trim,k]

theorem agree (v f xs) (h : Before xs) :
    inspect .beforeNext v f xs=inspect .final v f xs := by
  simp [inspect,alternative,unchanged _ h]

end Dogma.Personal.Amend.Chain.Later
