import CodexBPasoConjunto

/- Codex B · Del certificado de dos naturales a todas las entradas
   de una lista o de un intervalo. El cálculo de las posiciones de
   un intervalo usa una suma geométrica y su primera derivada. -/
namespace CodexBCarriles
open Salidas Reinicios
attribute [local irreducible] T peso iterar R
variable {n d x z w : ℕ} {f : ℕ → ℕ}

theorem antes (d x : ℕ) : iterar d x≤2^d*x ∧ peso d x≤d := by
  induction d generalizing x with
  | zero => simp [iterar,peso]
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (T x)
    rw [iterar,peso,pow_succ,mul_assoc]
    exact ⟨a.trans (Nat.mul_le_mul_left _ (acotado _)),by omega⟩

theorem verifica (p : ∀ i<n, 2^d*f i<R) (q : d<R) (a : z<R) (b : w<R)
    (hc : lote (canales n) d (junta n f) 0=(z*canales n,w*canales n)) :
    ∀ i<n, iterar d (f i)=z ∧ peso d (f i)=w := by
  rw [corre p,zero_add,Prod.mk.injEq] at hc
  obtain ⟨u,v⟩ := hc
  rw [canales,constante] at u v
  have j : Cabe n (fun i=>iterar d (f i)) :=
    fun i h=>lt_of_le_of_lt (antes d _).1 (p i h)
  have k : Cabe n (fun i=>peso d (f i)) :=
    fun _ _=>lt_of_le_of_lt (antes d _).2 q
  exact fun i h=>⟨separa j (fun _ _=>a) u i h,separa k (fun _ _=>b) v i h⟩

def unos (n : ℕ) := (2^(1024*n)-1)/(R-1)
def indices (n : ℕ) := (n*2^(1024*n)-R*unos n)/(R-1)

theorem geom (n : ℕ) : (R-1)*canales n+1=R^n := by
  induction n with
  | zero => simp [canales,junta]
  | succ n ih =>
    rw [pow_succ,←ih,show canales (n+1)=1+R*canales n by rw [canales,junta];rfl]
    have h := base
    calc
      _ = (R-1)+1+(R-1)*canales n*R := by ring
      _ = _ := by rw [Nat.sub_add_cancel h.le];ring

theorem unos_eq (n : ℕ) : unos n=canales n := by
  have p : 0<R-1 := Nat.sub_pos_of_lt base
  have h : 2^(1024*n)=R^n := by rw [pow_mul,R]
  rw [unos,h,←geom,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ p]

theorem pondera (n : ℕ) :
    (R-1)*junta n (fun i=>i)+R*canales n=n*R^n := by
  induction n with
  | zero => simp [canales,junta]
  | succ n ih =>
    have t : canales (n+1)=1+R*canales n := by rw [canales,junta];rfl
    have g : junta n (fun i=>i+1)=junta n (fun i=>i)+canales n := (suma ..).symm
    rw [pow_succ,add_mul,←mul_assoc,←ih,t,junta,g]
    have h := geom n
    rw [←h]
    ring

theorem indices_eq (n : ℕ) : indices n=junta n (fun i=>i) := by
  have p : 0<R-1 := Nat.sub_pos_of_lt base
  have h : 2^(1024*n)=R^n := by rw [pow_mul,R]
  rw [indices,h,unos_eq,←pondera,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ p]

def prueba (x n d z w : ℕ) : Bool :=
  let u := unos n
  lote u d (x*u+indices n) 0 == (z*u,w*u)

theorem intervalo (h : 2^d*(x+n)≤R) (q : d<R) (a : z<R) (b : w<R)
    (hc : prueba x n d z w=true) :
    ∀ i<n, iterar d (x+i)=z ∧ peso d (x+i)=w := by
  have l : ∀ i<n, 2^d*(x+i)<R := fun _ hi=>lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hi x) (by positivity)) h
  apply verifica (f:=fun i=>x+i) l q a b
  rw [prueba,beq_iff_eq,unos_eq,indices_eq] at hc
  have e : x*canales n=junta n (fun _=>x) := constante _ _
  rw [e,suma] at hc
  exact hc

end CodexBCarriles
#print axioms CodexBCarriles.verifica
#print axioms CodexBCarriles.intervalo
