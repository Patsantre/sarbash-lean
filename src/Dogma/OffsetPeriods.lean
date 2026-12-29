import Dogma.OffsetAuthorList
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook




structure Period where
  due : Moment
  amount : Nat
  deriving Repr, DecidableEq

def future : Moment → List Period → Prop
  | _,[] => True
  | t,a::xs => t.earlier a.due=true ∧ 0<a.amount ∧ future a.due xs
def total : List Period → Nat
  | [] => 0
  | a::xs => a.amount + total xs



def sooner (n : Nat) : List Period → List Period
  | [] => []
  | a::xs => {a with amount:=a.amount-n} :: sooner (n-a.amount) xs

inductive SameDates : List Period → List Period → Prop
  | nil : SameDates [] []
  | cons {a b : Period} {xs ys} :
    a.due=b.due → b.amount≤a.amount → SameDates xs ys → SameDates (a::xs) (b::ys)

theorem existsPlan (n xs) :
    SameDates xs (sooner n xs) ∧ total (sooner n xs)=total xs-n := by
  induction xs generalizing n with
  | nil => exact ⟨.nil,by simp [sooner,total]⟩
  | cons a xs ih =>
    obtain ⟨h,v⟩ := ih (n-a.amount)
    exact ⟨.cons rfl (Nat.sub_le ..) h,by simp only [sooner,total,v]; omega⟩

theorem oneLess (xs ys) (same : SameDates xs ys) (lower : total ys<total xs) :
    ∃ a ∈ xs, ∃ b ∈ ys, a.due=b.due ∧ b.amount<a.amount := by
  induction same with
  | nil => exact False.elim (Nat.lt_irrefl _ lower)
  | @cons a b xs ys eq le _ ih =>
    by_cases k : b.amount<a.amount
    · exact ⟨a,List.mem_cons_self ..,b,List.mem_cons_self ..,eq,k⟩
    simp only [total] at lower
    obtain ⟨u,h,v,w,r⟩ := ih (by omega)
    exact ⟨u,List.mem_cons_of_mem _ h,v,List.mem_cons_of_mem _ w,r⟩

theorem dueLater (t xs) (ok : future t xs) (a) (m : a ∈ xs) :
    t.earlier a.due=true := by
  induction xs generalizing t with
  | nil => cases m
  | cons b xs ih =>
    obtain ⟨prior,_,later⟩ := ok
    rcases List.mem_cons.mp m with rfl|h
    · exact prior
    have right := ih _ later h
    rw [Moment.before_iff] at prior right ⊢
    omega

theorem shortfall (t xs n) (ok : future t xs) (pos : 0<n) (le : n≤total xs) :
    (∃ ys, SameDates xs ys ∧ total ys+n=total xs) ∧
    (∀ ys, SameDates xs ys → total ys+n=total xs →
      ∃ a ∈ xs, ∃ b ∈ ys, t.earlier a.due=true ∧ a.due=b.due ∧ b.amount<a.amount) := by
  obtain ⟨dates,lower⟩ := existsPlan n xs
  refine ⟨⟨_,dates,by omega⟩,?_⟩
  intro ys h eq
  obtain ⟨a,m,b,k,s,d⟩ := oneLess xs ys h (by omega)
  exact ⟨a,m,b,k,dueLater _ _ ok _ m,s,d⟩
end Dogma.Offset.Register.Audit.Dates.Roles.Outlook
