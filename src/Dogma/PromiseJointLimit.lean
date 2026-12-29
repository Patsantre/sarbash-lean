import Dogma.PromiseArticles



set_option autoImplicit false
namespace Dogma.Personal.Promise.Portfolio.Articles
def ready (f : Credit) (n : Nat) (xs : List Bill) :=
  admitted f n [] && Many.distinct (xs.map ref) && xs.all (consistent f)

def fields (f : Credit) (xs : List Bill) := (xs.map (items f)).join

def maximum (f : Credit) (n : Nat) (xs : List Bill) :=
  if ready f n xs then some (min (free f n) (total (fields f xs))) else none

def accept (f : Credit) (n : Nat) (xs : List Bill) (ys : List Nat) :=
  ready f n xs && check (free f n) (fields f xs) ys

theorem eligibleBook (f n xs) : ready f n xs=true ↔
    admitted f n []=true ∧ Many.Distinct (xs.map ref) ∧ ∀ x ∈ xs, consistent f x=true := by
  simp only [ready,Many.distinct_iff,Bool.and_eq_true,List.all_eq_true,and_assoc]

theorem exact (f n xs ys) : accept f n xs ys=true ↔
    admitted f n []=true ∧ Many.Distinct (xs.map ref) ∧ (∀ x ∈ xs, consistent f x=true) ∧
    Maximal (n-paid f) (fields f xs) ys := by
  simp only [accept,Bool.and_eq_true,eligibleBook,all,free,and_assoc]

theorem possible (f n xs q) : maximum f n xs=some q ↔
    ∃ ys, accept f n xs ys=true ∧ total ys=q := by
  unfold maximum
  cases h : ready f n xs
  · simp [accept,h]
  simp only [if_true,Option.some.injEq]
  constructor
  · intro a
    exact ⟨_,(Bool.and_eq_true ..).mpr ⟨h,live ..⟩,(attain ..).2.trans a⟩
  rintro ⟨ys,u,rfl⟩
  exact ((beq_iff_eq ..).mp (Bool.and_eq_true .. |>.mp ((Bool.and_eq_true ..).mp u).2).2).symm

theorem capped (f n xs q) (h : maximum f n xs=some q) :
    f.deed.totalPaymentLimit=some n ∧ f.deed.remainingLimit f.cut.day (events f)=some (n-paid f) ∧
    paid f+q≤n ∧ q≤total (fields f xs) ∧
    (q<total (fields f xs) → paid f+q=n) := by
  obtain ⟨ys,v,rfl⟩ := (possible ..).mp h
  have u := (exact ..).mp v |>.1
  simp only [admitted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at u
  obtain ⟨_,_,_,_,c,_,_,_,le,_⟩ := u
  have a := ((Bool.and_eq_true ..).mp v).2
  simp only [check,Bool.and_eq_true,beq_iff_eq,free] at a
  exact ⟨c,previous _ _ c,by omega,by omega,by omega⟩




theorem oldBound (f n xs q) (h : maximum f n xs=some q) (ds : List Exposure) (loss hearing r)
    (s : f.deed.amount f.cut.day ds (events f) loss hearing=.ok r) :
    paid f+r≤n ∧ paid f+q≤n := by
  obtain ⟨a,_,k,_⟩ := capped _ _ _ _ h
  have e : r≤n-paid f := Obligations.Surety.withinAgreedLimitAtHearing _ _ _ _ _ _ _ _ a s
  exact ⟨by omega,k⟩

theorem allPieces (f n xs ys) (h : accept f n xs ys=true) (x) (hx : x∈xs) (c) :
    applied f x c + left f x c=Volume.net x.gross c ∧
    (0<piece f x c → Within (setup f) (pick f x c) f.cut ∧
       applied f x c + piece f x c=Volume.net x.gross c) := by
  have a := balance _ _ (((exact ..).mp h).2.2.1 x hx) c
  refine ⟨a,fun l => ?_⟩
  rcases (piece_iff ..).mp (rfl : piece f x c=piece f x c) with ⟨w,g⟩|⟨_,g⟩
  · exact ⟨w,g ▸ a⟩
  omega
end Dogma.Personal.Promise.Portfolio.Articles
