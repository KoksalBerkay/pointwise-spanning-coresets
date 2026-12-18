import Init
import Init.Data.AC

/-!
# Determinant exchange certificate for spanning coresets

This dependency-free certificate isolates the ordered-ring algebra of the
proof.  Matrix determinant, inverse and Schur complement interpretations
of the scalar quantities, and the Euclidean geometry, are in the paper.
The algebra below is universal, not an enumeration of numerical cases.
-/

namespace SpanningCoreset

universe u

/-- The fragment of ordered commutative-ring laws used in the certificate.
    We use addition-only equalities so that signs are not hidden by division. -/
class Laws (R : Type u) [Add R] [Mul R] [OfNat R 0] [OfNat R 1] [LE R] : Prop where
  addAssoc : ∀ (a b c : R), (a+b)+c = a+(b+c)
  addComm : ∀ (a b : R), a+b = b+a
  mulAssoc : ∀ (a b c : R), (a*b)*c = a*(b*c)
  mulComm : ∀ (a b : R), a*b = b*a
  zeroAdd : ∀ (a : R), 0+a = a
  oneMul : ∀ (a : R), 1*a = a
  zeroMul : ∀ (a : R), 0*a = 0
  mulAdd : ∀ (a b c : R), a*(b+c) = a*b+a*c
  addEqCancel : ∀ (c a b : R), a+c = b+c → a=b
  leRefl : ∀ (a : R), a ≤ a
  leTrans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  leAdd : ∀ (c : R) {a b : R}, a ≤ b → a+c ≤ b+c
  leAddCancel : ∀ (c : R) {a b : R}, a+c ≤ b+c → a ≤ b
  leMul : ∀ (c : R) {a b : R}, 0 ≤ c → a ≤ b → c*a ≤ c*b
  zeroLeOne : (0 : R) ≤ 1
  squareBound : ∀ (a : R), a+a ≤ a*a+1

variable {R : Type u} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] [LE R] [Laws R]

local instance : Trans (fun (a b : R) => a≤b) (fun (a b : R) => a≤b) (fun (a b : R) => a≤b) :=
  ⟨Laws.leTrans⟩

local instance : Std.Associative (fun (a b : R) => a+b) := ⟨Laws.addAssoc⟩
local instance : Std.Commutative (fun (a b : R) => a+b) := ⟨Laws.addComm⟩
local instance : Std.Associative (fun (a b : R) => a*b) := ⟨Laws.mulAssoc⟩
local instance : Std.Commutative (fun (a b : R) => a*b) := ⟨Laws.mulComm⟩

theorem addZero (a : R) : a+0=a := by
  rw [Laws.addComm, Laws.zeroAdd]

theorem mulOne (a : R) : a*1=a := by
  rw [Laws.mulComm, Laws.oneMul]

theorem mulZero (a : R) : a*0=0 := by
  rw [Laws.mulComm, Laws.zeroMul]

theorem addMul (a b c : R) : (a+b)*c=a*c+b*c := by
  rw [Laws.mulComm (a+b), Laws.mulAdd, Laws.mulComm c a, Laws.mulComm c b]

theorem leAddLeft (c : R) {a b : R} (h : a≤b) : c+a≤c+b := by
  simpa only [Laws.addComm c] using Laws.leAdd c h

def num : Nat → R
  | 0 => 0
  | n+1 => num n+1

def power (x : R) : Nat → R
  | 0 => 1
  | n+1 => x*power x n

theorem num_nonneg (n : Nat) : (0:R) ≤ num n := by
  induction n with
  | zero => exact Laws.leRefl 0
  | succ n ih =>
    change 0 ≤ num n+1
    have h₁ : (0:R) ≤ num n+0 := by simpa only [addZero] using ih
    exact Laws.leTrans h₁ (leAddLeft (num n) Laws.zeroLeOne)

/-- Bernoulli's inequality in its addition-only form. -/
theorem bernoulli (x : R) (n : Nat) (hx : 0≤x) :
    1+num n*x ≤ power x n+num n := by
  induction n with
  | zero =>
    simp only [num, power, Laws.zeroMul, addZero]
    exact Laws.leRefl 1
  | succ n ih =>
    change 1+(num n+1)*x ≤ x*power x n+(num n+1)
    apply Laws.leAddCancel (num n*x)
    calc
      (1+(num n+1)*x)+num n*x = num n*(x+x)+(1+x) := by
        simp only [addMul, Laws.mulAdd, Laws.oneMul]
        ac_rfl
      _ ≤ num n*(x*x+1)+(1+x) :=
        Laws.leAdd _ (Laws.leMul _ (num_nonneg n) (Laws.squareBound x))
      _ = x*(1+num n*x)+(1+num n) := by
        simp only [Laws.mulAdd, mulOne]
        ac_rfl
      _ ≤ x*(power x n+num n)+(1+num n) :=
        Laws.leAdd _ (Laws.leMul _ hx ih)
      _ = (x*power x n+(num n+1))+num n*x := by
        simp only [Laws.mulAdd]
        ac_rfl

/-- The determinant factor `(1+b*p)*(1-b*j)+(b*g)^2` is expressed with
    `u=1-b*j`. This lemma verifies the determinant's expanded increment. -/
theorem rankTwoIncrement (b p j g u d : R)
    (hu : u+b*j=1)
    (hd : d+(1+b*p)*j=p+b*(g*g)) :
    b*d+1=(1+b*p)*u+(b*g)*(b*g) := by
  apply Laws.addEqCancel (b*((1+b*p)*j))
  calc
    (b*d+1)+b*((1+b*p)*j) = 1+b*(d+(1+b*p)*j) := by
      simp only [Laws.mulAdd]
      ac_rfl
    _ = 1+b*(p+b*(g*g)) := by rw [hd]
    _ = (1+b*p)*1+(b*g)*(b*g) := by
      simp only [Laws.mulAdd, mulOne]
      ac_rfl
    _ = (1+b*p)*(u+b*j)+(b*g)*(b*g) := by rw [hu]
    _ = ((1+b*p)*u+(b*g)*(b*g))+b*((1+b*p)*j) := by
      simp only [Laws.mulAdd]
      ac_rfl

/-- The joint Gram update, including a positive shift in the last pivot.
    `w` is the shifted last pivot, `i` its inverse, and `v'` the updated
    complementary leverage.  If `p',g'` are the corresponding bordered
    leverages, then the theorem gives the coefficient after subtracting
    the old determinant term.  It does not divide by the unshifted pivot. -/
theorem borderedExchange (b p g v w i a c vp : R)
    (hi : w*i=1) (hv : vp+b*((c*c)*i)=v) :
    w*((1+b*(p+(a*a)*i))*vp+(b*(g+(a*c)*i))*(b*(g+(a*c)*i)))+
      b*((1+b*p)*(c*c)) =
    w*((1+b*p)*v+(b*g)*(b*g))+
      (b*(v*(a*a))+(b*((b*g)*(a*c))+b*((b*g)*(a*c)))) := by
  have k : (1+b*(p+(a*a)*i))*vp+
        ((1+b*p)*(b*((c*c)*i)) +
          ((b*((a*a)*i))*(b*((c*c)*i)))) =
      (1+b*(p+(a*a)*i))*v := by
    rw [← hv]
    simp only [Laws.mulAdd, addMul]
    ac_rfl
  have kg :
      (b*(g+(a*c)*i))*(b*(g+(a*c)*i)) =
      (b*g)*(b*g) + ((b*((a*a)*i))*(b*((c*c)*i)) +
        (b*((b*g)*(a*c))*i + b*((b*g)*(a*c))*i)) := by
    simp only [Laws.mulAdd, addMul]
    ac_rfl
  have kl :
      ((1+b*(p+(a*a)*i))*vp+
        (b*(g+(a*c)*i))*(b*(g+(a*c)*i))) +
          (1+b*p)*(b*((c*c)*i)) =
        (1+b*p)*v+(b*g)*(b*g) +
          (b*(v*(a*a))*i + (b*((b*g)*(a*c))*i+b*((b*g)*(a*c))*i)) := by
    rw [kg]
    calc
      (1+b*(p+(a*a)*i))*vp+
          ((b*g)*(b*g)+
            ((b*((a*a)*i))*(b*((c*c)*i))+(b*((b*g)*(a*c))*i+b*((b*g)*(a*c))*i)))+
          (1+b*p)*(b*((c*c)*i)) =
        ((1+b*(p+(a*a)*i))*vp+
            ((1+b*p)*(b*((c*c)*i))+((b*((a*a)*i))*(b*((c*c)*i)))))+
          ((b*g)*(b*g)+(b*((b*g)*(a*c))*i+b*((b*g)*(a*c))*i)) := by ac_rfl
      _ = (1+b*(p+(a*a)*i))*v+
          ((b*g)*(b*g)+(b*((b*g)*(a*c))*i+b*((b*g)*(a*c))*i)) := by rw [k]
      _ = _ := by
        simp only [Laws.mulAdd, addMul]
        ac_rfl
  calc
    w*((1+b*(p+(a*a)*i))*vp+(b*(g+(a*c)*i))*(b*(g+(a*c)*i)))+
      b*((1+b*p)*(c*c)) =
    w*(((1+b*(p+(a*a)*i))*vp+(b*(g+(a*c)*i))*(b*(g+(a*c)*i)))+
      (1+b*p)*(b*((c*c)*i))) := by
      conv => rhs; rw [Laws.mulAdd]
      have hci : w*((1+b*p)*(b*((c*c)*i)))=(w*i)*(b*((1+b*p)*(c*c))) := by ac_rfl
      rw [hci, hi, Laws.oneMul]
    _ = _ := by
      rw [kl]
      simp only [Laws.mulAdd]
      have ha : w*(b*(v*(a*a))*i)=(w*i)*(b*(v*(a*a))) := by ac_rfl
      have hc : w*(b*((b*g)*(a*c))*i)=(w*i)*(b*((b*g)*(a*c))) := by ac_rfl
      rw [ha, hc, hi, Laws.oneMul, Laws.oneMul]

/-- A maximizing score at a possible replacement implies the cleared
    tangent inequality for its leverage and residual increments. -/
theorem tangentFromScore (h : Nat) (t q qp κ ρ b D E s : R)
    (ht : 0≤t) (hk : 0≤κ) (hρ : 0≤ρ) (hs : 0≤s) (hbs : s*b=1)
    (hqt : t*num h=q) (hqp : q*ρ=qp)
    (hmax : κ*power ρ h≤1)
    (hd : b*D+1=κ) (he : b*E+κ*q=κ*qp) :
    t*D+E≤0 := by
  have h₁ : κ*(1+num h*ρ) ≤ κ*(power ρ h+num h) :=
    Laws.leMul κ hk (bernoulli ρ h hρ)
  have h₂ : κ*(power ρ h+num h) ≤ 1+κ*num h := by
    rw [Laws.mulAdd]
    exact Laws.leAdd _ hmax
  have h₃ : t*(κ*(1+num h*ρ)) ≤ t*(1+κ*num h) :=
    Laws.leMul t ht (Laws.leTrans h₁ h₂)
  have hl : t*(κ*(1+num h*ρ))=t*κ+κ*qp := by
    simp only [Laws.mulAdd, mulOne]
    have h₄ : t*(κ*(num h*ρ))=κ*((t*num h)*ρ) := by ac_rfl
    rw [h₄, hqt, hqp]
  have hr : t*(1+κ*num h)=t+κ*q := by
    simp only [Laws.mulAdd, mulOne]
    have h₄ : t*(κ*num h)=κ*(t*num h) := by ac_rfl
    rw [h₄,hqt]
  rw [hl, hr] at h₃
  have h₄ : b*(t*D+E)+(t+κ*q) ≤ 0+(t+κ*q) := by
    rw [Laws.zeroAdd]
    calc
      b*(t*D+E)+(t+κ*q)=t*(b*D+1)+(b*E+κ*q) := by
        simp only [Laws.mulAdd, mulOne]
        ac_rfl
      _=t*κ+κ*qp := by rw [hd, he]
      _≤t+κ*q := h₃
  have h₅ := Laws.leMul s hs (Laws.leAddCancel _ h₄)
  rw [mulZero] at h₅
  have hs' : s*(b*(t*D+E))=t*D+E := by rw [← Laws.mulAssoc, hbs, Laws.oneMul]
  simpa only [hs'] using h₅

/-! The following lemmas sum over the selected occurrences.  Repeated
indices are permitted, as in the optimization in the paper. -/

def total {J : Type v} (f : J → R) : List J → R
  | [] => 0
  | j::js => f j + total f js

omit [Mul R] [OfNat R 1] [LE R] [Laws R] in
theorem total_congr {J : Type v} (l : List J) (f g : J→R)
    (h : ∀ j ∈ l, f j=g j) : total f l=total g l := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    have hj : f j=g j := h j List.mem_cons_self
    have hs : ∀ i ∈ js, f i=g i := fun i hi => h i (List.mem_cons_of_mem j hi)
    simp only [total, hj, ih hs]

theorem total_plus {J : Type v} (l : List J) (f g : J→R) :
    total (fun j => f j+g j) l=total f l+total g l := by
  induction l with
  | nil => simp only [total, Laws.zeroAdd]
  | cons j js ih =>
    simp only [total]
    rw [ih]
    ac_rfl

theorem total_mul {J : Type v} (l : List J) (b : R) (f : J→R) :
    total (fun j => b*f j) l=b*total f l := by
  induction l with
  | nil => simp only [total, mulZero]
  | cons j js ih =>
    simp only [total, ih, Laws.mulAdd]

theorem total_const {J : Type v} (l : List J) (b : R) :
    total (fun _ => b) l=num l.length*b := by
  induction l with
  | nil => simp only [total, List.length_nil, num, Laws.zeroMul]
  | cons j js ih =>
    simp only [total, List.length_cons, num, addMul, Laws.oneMul, ih]
    ac_rfl

theorem total_nonpos {J : Type v} (l : List J) (f : J→R)
    (h : ∀ j ∈ l, f j≤0) : total f l ≤ 0 := by
  induction l with
  | nil => exact Laws.leRefl 0
  | cons j js ih =>
    have hj : f j≤0 := h j List.mem_cons_self
    have hs : ∀ i ∈ js, f i≤0 := fun i hi => h i (List.mem_cons_of_mem j hi)
    change f j + total f js ≤ 0
    calc
      f j + total f js ≤ 0+total f js := Laws.leAdd _ hj
      _ = total f js := Laws.zeroAdd _
      _ ≤ 0 := ih hs

/-- Per-occurrence data after projecting onto a test point.
    `gammaSq` is the squared bilinear leverage,
    `resSq` the old residual norm squared, and
    `mixed` the bilinear leverage times the residual inner product. -/
structure Exchange (R : Type u) where
  ell : R
  gammaSq : R
  resSq : R
  mixed : R
  detInc : R
  resInc : R

/-- Sums the rank-two determinant increments. -/
theorem sum_det (l : List (Exchange R)) (b s r p : R)
    (hsize : num l.length=s) (hbs : b*s=1)
    (hell : b*total Exchange.ell l=r) (hγ : b*total Exchange.gammaSq l=p)
    (loc : ∀ j ∈ l, j.detInc+(1+b*p)*j.ell=p+b*j.gammaSq) :
    b*total Exchange.detInc l+(1+b*p)*r=p+b*p := by
  have hs := total_congr l
    (fun j => j.detInc+(1+b*p)*j.ell) (fun j => p+b*j.gammaSq) loc
  simp only [total_plus, total_mul, total_const, hsize] at hs
  calc
    b*total Exchange.detInc l+(1+b*p)*r =
      b*(total Exchange.detInc l+(1+b*p)*total Exchange.ell l) := by
      rw [← hell, Laws.mulAdd]
      ac_rfl
    _ = b*(s*p+b*total Exchange.gammaSq l) := by rw [hs]
    _ = p+b*p := by
      rw [hγ, Laws.mulAdd, ← Laws.mulAssoc b s, hbs, Laws.oneMul]

/-- Sums the cleared Schur-complement residual increments. -/
theorem sum_res (l : List (Exchange R)) (b s r p q U : R)
    (hsize : num l.length=s) (hbs : b*s=1)
    (hell : b*total Exchange.ell l=r)
    (hq : b*total Exchange.resSq l=q) (hm : b*total Exchange.mixed l=0)
    (loc : ∀ j ∈ l,
      j.resInc+((b*U)*j.ell+(1+b*p)*j.resSq)=U+(b*j.mixed+b*j.mixed)) :
    b*total Exchange.resInc l+((b*r)*U+(1+b*p)*q)=U := by
  have hs := total_congr l
    (fun j => j.resInc+((b*U)*j.ell+(1+b*p)*j.resSq))
    (fun j => U+(b*j.mixed+b*j.mixed)) loc
  simp only [total_plus, total_mul, total_const, hsize, hm, addZero] at hs
  calc
    b*total Exchange.resInc l+((b*r)*U+(1+b*p)*q)=
      b*(total Exchange.resInc l+((b*U)*total Exchange.ell l+
        (1+b*p)*total Exchange.resSq l)) := by
      rw [← hell, ← hq]
      simp only [Laws.mulAdd]
      ac_rfl
    _ = b*(s*U) := by rw [hs]
    _ = U := by rw [← Laws.mulAssoc, hbs, Laws.oneMul]

/-- The leverage terms cancel when the determinant weight is `q/h`
    and `h+r=s+1`. This equality is the summed exchange identity. -/
theorem cancellation (D E b s r p q U h t : R)
    (hbs : b*s=1) (hhr : h+r=s+1) (ht : t*h=q)
    (hD : D+(1+b*p)*r=p+b*p)
    (hE : E+((b*r)*U+(1+b*p)*q)=U) :
    (t*D+E)+((b*r)*U+(q+t*r))=U := by
  have hX : t*(p+b*p)=b*p*q + t*((b*p)*r) := by
    calc
      t*(p+b*p) = (b*p)*(t*(s+1)) := by
        rw [Laws.mulAdd t s, mulOne, Laws.mulAdd, Laws.mulAdd]
        have hh : (b*p)*(t*s)=t*((b*s)*p) := by ac_rfl
        rw [hh, hbs, Laws.oneMul]
        ac_rfl
      _= (b*p)*(t*(h+r)) := by rw [hhr]
      _=b*p*q+t*((b*p)*r) := by
        rw [Laws.mulAdd t h, ht, Laws.mulAdd]
        ac_rfl
  have hD' : t*D + t*r + t*((b*p)*r) = b*p*q+t*((b*p)*r) := by
    calc
      t*D + t*r + t*((b*p)*r) = t*(D+(1+b*p)*r) := by
        simp only [Laws.mulAdd, addMul, Laws.oneMul]
        ac_rfl
      _ = t*(p+b*p) := by rw [hD]
      _ = _ := hX
  have hDC : t*D+t*r=b*p*q := Laws.addEqCancel _ _ _ hD'
  calc
    (t*D+E)+((b*r)*U+(q+t*r)) =
      E+((b*r)*U+(q+(t*D+t*r))) := by ac_rfl
    _ = E+((b*r)*U+(q+b*p*q)) := by rw [hDC]
    _ = E+((b*r)*U+(1+b*p)*q) := by simp only [addMul, Laws.oneMul]
    _ = U := hE

/-- Exact, all-parameter upper bound:
    `k*h*U ≤ s*(s+1)*q` where `k=s-r` and `h=k+1`. -/
theorem summedBound (l : List (Exchange R)) (b s r p q U k h t : R)
    (hsize : num l.length=s) (hb : 0≤b) (hsh : 0≤s*h)
    (hbs : b*s=1) (hks : k+r=s) (hkh : k+1=h) (ht : t*h=q)
    (hell : b*total Exchange.ell l=r) (hγ : b*total Exchange.gammaSq l=p)
    (hq : b*total Exchange.resSq l=q) (hm : b*total Exchange.mixed l=0)
    (locD : ∀ j ∈ l, j.detInc+(1+b*p)*j.ell=p+b*j.gammaSq)
    (locE : ∀ j ∈ l,
      j.resInc+((b*U)*j.ell+(1+b*p)*j.resSq)=U+(b*j.mixed+b*j.mixed))
    (tangent : ∀ j ∈ l, t*j.detInc+j.resInc≤0) :
    (k*h)*U≤s*(s+1)*q := by
  have hD := sum_det l b s r p hsize hbs hell hγ locD
  have hE := sum_res l b s r p q U hsize hbs hell hq hm locE
  have hhr : h+r=s+1 := by
    rw [← hkh, ← hks]
    ac_rfl
  have hZ := cancellation (b*total Exchange.detInc l) (b*total Exchange.resInc l)
    b s r p q U h t hbs hhr ht hD hE
  have hN := Laws.leMul b hb (total_nonpos l (fun j => t*j.detInc+j.resInc) tangent)
  rw [mulZero] at hN
  simp only [total_plus, total_mul, Laws.mulAdd] at hN
  have hN' : t*(b*total Exchange.detInc l)+b*total Exchange.resInc l≤0 := by
    have hh : t*(b*total Exchange.detInc l)=b*(t*total Exchange.detInc l) := by ac_rfl
    rw [hh]
    exact hN
  have hU := Laws.leAdd ((b*r)*U+(q+t*r)) hN'
  rw [hZ, Laws.zeroAdd] at hU
  have hu : U=(b*k)*U+(b*r)*U := by
    calc
      U=1*U := by rw [Laws.oneMul]
      _=(b*s)*U := by rw [hbs]
      _=(b*k)*U+(b*r)*U := by rw [← hks, Laws.mulAdd, addMul]
  have hK : (b*k)*U≤q+t*r := by
    apply Laws.leAddCancel ((b*r)*U)
    calc
      (b*k)*U+(b*r)*U=U := hu.symm
      _≤(b*r)*U+(q+t*r) := hU
      _=q+t*r+(b*r)*U := by ac_rfl
  have hP := Laws.leMul (s*h) hsh hK
  calc
    (k*h)*U=((b*s)*(k*h))*U := by rw [hbs, Laws.oneMul]
    _=(s*h)*((b*k)*U) := by ac_rfl
    _≤(s*h)*(q+t*r) := hP
    _=s*(s+1)*q := by
      calc
        (s*h)*(q+t*r)=s*(h*q+(t*h)*r) := by
          simp only [Laws.mulAdd]
          ac_rfl
        _=s*((h+r)*q) := by rw [ht, addMul, Laws.mulComm r q]
        _=s*(s+1)*q := by rw [hhr, Laws.mulAssoc]

/-- The modeled geometric criterion: a maximal determinant-weighted
    sample, with the four Gram/normal-equation summaries stated
    explicitly, satisfies the bound against any test point. -/
theorem finiteExchangeCertificate (l : List (Exchange R)) (b s r p q U k t : R) (n : Nat)
    (hsize : num l.length=s) (hb : 0≤b) (hs : 0≤s) (ht0 : 0≤t) (hsh : 0≤s*num n)
    (hbs : b*s=1) (hks : k+r=s) (hkh : k+1=num n) (ht : t*num n=q)
    (hell : b*total Exchange.ell l=r) (hγ : b*total Exchange.gammaSq l=p)
    (hq : b*total Exchange.resSq l=q) (hm : b*total Exchange.mixed l=0)
    (locD : ∀ j ∈ l, j.detInc+(1+b*p)*j.ell=p+b*j.gammaSq)
    (locE : ∀ j ∈ l,
      j.resInc+((b*U)*j.ell+(1+b*p)*j.resSq)=U+(b*j.mixed+b*j.mixed))
    (κ ρ q' : Exchange R → R)
    (exchange : ∀ j ∈ l, 0≤κ j ∧ 0≤ρ j ∧ q*ρ j=q' j ∧
      κ j*power (ρ j) n≤1 ∧ b*j.detInc+1=κ j ∧
      b*j.resInc+κ j*q=κ j*q' j) :
    (k*num n)*U≤s*(s+1)*q := by
  apply summedBound l b s r p q U k (num n) t hsize hb hsh hbs hks hkh ht hell hγ hq hm locD locE
  intro j hj
  obtain ⟨hκ, hρ, hq', hmax, hd, he⟩ := exchange j hj
  exact tangentFromScore n t q (q' j) (κ j) (ρ j) b j.detInc j.resInc s
    ht0 hκ hρ hs (by rw [Laws.mulComm, hbs]) ht hq' hmax hd he

#print axioms rankTwoIncrement
#print axioms borderedExchange
#print axioms tangentFromScore
#print axioms cancellation
#print axioms summedBound
#print axioms finiteExchangeCertificate

/-- Convert the positive-shift joint determinant result into the
    unshifted one by canceling the common cofactor `κ`. This also works
    for `κ=0` (a singular new sample) or `q=0` (a zero old coordinate). -/
theorem shiftedCofactorCancellation (b p g v q i a c vp κ q' : R)
    (hi : (q+1)*i=1) (hv : vp+b*((c*c)*i)=v)
    (hκ : κ=(1+b*p)*v+(b*g)*(b*g))
    (hcofactor :
      (q+1)*((1+b*(p+(a*a)*i))*vp+(b*(g+(a*c)*i))*(b*(g+(a*c)*i)))=κ*(q'+1)) :
    κ*q'+b*((1+b*p)*(c*c)) =
      κ*q+(b*(v*(a*a))+(b*((b*g)*(a*c))+b*((b*g)*(a*c)))) := by
  have h := borderedExchange b p g v (q+1) i a c vp hi hv
  rw [hcofactor, ← hκ] at h
  simp only [Laws.mulAdd, mulOne, addMul, Laws.oneMul] at h
  apply Laws.addEqCancel κ
  calc
    (κ*q'+b*((1+b*p)*(c*c)))+κ =
      (κ*q'+κ)+(b*(c*c)+b*((b*p)*(c*c))) := by
        simp only [Laws.mulAdd, addMul, Laws.oneMul]
        ac_rfl
    _ = (q*κ+κ)+(b*(v*(a*a))+(b*((b*g)*(a*c))+b*((b*g)*(a*c)))) := h
    _ = (κ*q+(b*(v*(a*a))+(b*((b*g)*(a*c))+b*((b*g)*(a*c)))))+κ := by ac_rfl

/-- Sum the unshifted cofactor identity over any finite output-coordinate
    list, and recover the cleared residual increment used by the
    sample-size optimization. -/
theorem vectorResidualIncrement {J : Type v} (l : List J)
    (b s p j g v κ E : R) (q q' a c : J→R)
    (hbs : s*b=1) (hv : v+b*j=1)
    (hE : b*E+κ*total q l=κ*total q' l)
    (coord : ∀ i ∈ l, κ*q' i+b*((1+b*p)*(c i*c i)) =
      κ*q i+(b*(v*(a i*a i))+(b*((b*g)*(a i*c i))+b*((b*g)*(a i*c i))))) :
    E+((b*total (fun i => a i*a i) l)*j+(1+b*p)*total (fun i => c i*c i) l) =
      total (fun i => a i*a i) l+
        (b*(g*total (fun i => a i*c i) l)+b*(g*total (fun i => a i*c i) l)) := by
  have h := total_congr l
    (fun i => κ*q' i+b*((1+b*p)*(c i*c i)))
    (fun i => κ*q i+(b*(v*(a i*a i))+(b*((b*g)*(a i*c i))+b*((b*g)*(a i*c i))))) coord
  simp only [total_plus, total_mul] at h
  rw [← hE] at h
  let A := total (fun i => a i*a i) l
  let C := total (fun i => c i*c i) l
  let V := total (fun i => a i*c i) l
  change (b*E+κ*total q l)+b*((1+b*p)*C) =
    κ*total q l+(b*(v*A)+(b*((b*g)*V)+b*((b*g)*V))) at h
  have he' : b*(E+(1+b*p)*C)=b*(v*A+(b*(g*V)+b*(g*V))) := by
    apply Laws.addEqCancel (κ*total q l)
    calc
      b*(E+(1+b*p)*C)+κ*total q l=(b*E+κ*total q l)+b*((1+b*p)*C) := by
        simp only [Laws.mulAdd]
        ac_rfl
      _=_ := h.trans (by simp only [Laws.mulAdd]; ac_rfl)
  have he'' : E+(1+b*p)*C=v*A+(b*(g*V)+b*(g*V)) := by
    have h' := congrArg (fun t => s*t) he'
    change s*(b*(E+(1+b*p)*C))=s*(b*(v*A+(b*(g*V)+b*(g*V)))) at h'
    rw [← Laws.mulAssoc s b, ← Laws.mulAssoc s b, hbs, Laws.oneMul, Laws.oneMul] at h'
    exact h'
  change E+((b*A)*j+(1+b*p)*C)=A+(b*(g*V)+b*(g*V))
  calc
    E+((b*A)*j+(1+b*p)*C) = (E+(1+b*p)*C)+(b*j)*A := by ac_rfl
    _ = (v*A+(b*(g*V)+b*(g*V)))+(b*j)*A := by rw [he'']
    _ = (v+b*j)*A+(b*(g*V)+b*(g*V)) := by
      rw [addMul]
      ac_rfl
    _ = A+(b*(g*V)+b*(g*V)) := by rw [hv, Laws.oneMul]

/-- The elementary order comparison from the exact exchange bound to the
    simpler squared approximation factor. `i` is (1/h). -/
theorem normalizedSquaredBound (k h s r q U i : R)
    (hk : 0≤k) (hs : 0≤s) (hr : 0≤r) (hi : 0≤i)
    (hsh : 0≤s*(s+1)) (hle : q≤1)
    (hks : k+r=s) (hkh : k+1=h) (hih : i*h=1)
    (bound : (k*h)*U≤s*(s+1)*q) :
    (k*k)*U≤s*s := by
  have h₁ : (k*h)*U≤s*(s+1) :=
    Laws.leTrans bound (by simpa only [mulOne] using Laws.leMul (s*(s+1)) hsh hle)
  have h₂ : k*((k*h)*U)≤k*(s*(s+1)) := Laws.leMul k hk h₁
  have h₃ : (0:R)≤s*r := by simpa only [mulZero] using Laws.leMul s hs hr
  have h₄ : k*(s*(s+1))+s*r=(s*s)*h := by
    rw [← hkh]
    have step : k*(s*(s+1))+s*r = (s*s)*k+s*(k+r) := by
      simp only [Laws.mulAdd, mulOne]
      ac_rfl
    rw [step, hks, Laws.mulAdd, mulOne]
  have h₅ : k*(s*(s+1))≤(s*s)*h := by
    calc
      k*(s*(s+1))=k*(s*(s+1))+0 := (addZero _).symm
      _≤k*(s*(s+1))+s*r := leAddLeft _ h₃
      _=(s*s)*h := h₄
  have h₆ := Laws.leMul i hi (Laws.leTrans h₂ h₅)
  have hL : i*(k*((k*h)*U))=(i*h)*((k*k)*U) := by ac_rfl
  have hR : i*((s*s)*h)=(i*h)*(s*s) := by ac_rfl
  rw [hL,hR,hih,Laws.oneMul,Laws.oneMul] at h₆
  exact h₆

#print axioms shiftedCofactorCancellation
#print axioms vectorResidualIncrement
#print axioms normalizedSquaredBound

end SpanningCoreset
