/- Gatas y Ratón. Antes de la fecha 66 no sirve ninguna visita con j≤i,
   ni las de j≤12 aunque se permita j>i. -/
import UnaVisita
namespace Franjas.Demora.Ejemplo
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def n := 365138383717900571848337056793066691032163395722455104258073058299
def m := 360976736417389357383543246309573168103525440577662683212734529531

def tope : Nat → Nat
  | 0 => n-1
  | k+1 => (3*tope k+1)/2

theorem limitado {u j k : Nat} (hu : u<n) (b : j≤k) : iterar j u ≤ tope k := by
  induction k generalizing j with
  | zero => rw [show j=0 by omega,iterar,tope]; omega
  | succ k ih =>
    rw [tope]
    cases j with
    | zero =>
      have e := ih (j:=0) (by omega)
      omega
    | succ j =>
      have e := ih (j:=j) (by omega)
      rw [sumar j 1,iterar,iterar]
      unfold T
      split <;> omega

theorem tres {u x j : Nat} (c : x%3=0) (e : iterar j u=x) : x≤u := by
  induction j generalizing x with
  | zero => rw [iterar] at e; omega
  | succ j ih =>
    rw [sumar j 1,iterar,iterar] at e
    have z := marcha (iterar j u)
    rw [e] at z
    unfold Paso at z
    have := ih (x:=iterar j u) (by omega) rfl
    omega

def sin : Nat → Nat → Bool
  | 0,x => n ≤ x
  | k+1,x => n ≤ x && (x%3 == 0 || tope (k+1) < x ||
      (sin k (2*x) && (x%3 != 2 || sin k ((2*x-1)/3))))

theorem excluye {k x j u : Nat} (s : sin k x) (b : j≤k)
    (e : iterar j u=x) (hu : u<n) : False := by
  induction k generalizing j x with
  | zero =>
    rw [show j=0 by omega,iterar] at e
    simp only [sin,decide_eq_true_eq] at s
    omega
  | succ k ih =>
    simp only [sin,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at s
    rcases s with ⟨a,(t|t)|⟨p,q⟩⟩
    · have := tres t e; omega
    · have := limitado hu b; omega
    cases j with
    | zero => rw [iterar] at e; omega
    | succ j =>
      rw [sumar j 1,iterar,iterar] at e
      have z := marcha (iterar j u)
      rw [e] at z
      unfold Paso at z
      rcases z with ⟨_,v⟩|⟨_,v⟩
      · exact ih p (j:=j) (by omega) (by omega)
      exact ih (q.resolve_left (by omega)) (j:=j) (by omega) (by omega)

-- La rama que vuelve al sitio anterior se justifica por inducción en la fecha.
def nueva (i x : Nat) : Bool :=
  let y := T x
  let k := max 12 (i+1)-1
  (2*y == x || sin k (2*y)) &&
  (y%3 != 2 || (2*y-1)/3 == x || sin k ((2*y-1)/3))

def fila (i x y : Nat) : Bool :=
  n≤x && 2*x≤17*n && 2*y≤17*n && (i==107 || x != y) && (65≤i || nueva i x)

def tabla : Nat → Nat → Nat → Bool
  | 0,x,y => fila 107 x y
  | k+1,x,y => fila (106-k) x y && tabla k (T x) (T y)

set_option maxHeartbeats 500000000 in
theorem lista : tabla 107 n (n+1) = true := by decide +kernel

theorem leer {k x y : Nat} (g : tabla k x y) (hk : k≤107) (i : Nat) (h : i≤k) :
    fila (107-k+i) (iterar i x) (iterar i y) := by
  induction k generalizing i x y with
  | zero =>
    rw [show i=0 by omega,iterar,iterar]
    exact g
  | succ k ih =>
    simp only [tabla,Bool.and_eq_true] at g
    cases i with
    | zero =>
      rw [iterar,iterar,show 107-(k+1)+0=106-k by omega]
      exact g.1
    | succ i =>
      rw [show 107-(k+1)+(i+1)=107-k+i by omega]
      exact ih g.2 (by omega) i (by omega)

theorem optima :
    1<n ∧ Llega n n (n+1) 0 0 107 ∧ (∀ i<107, iterar i n≠iterar i (n+1)) ∧
    0<m ∧ m<n ∧ T m=iterar 66 n ∧
    (∀ i<66, ∀ j≤max 12 i, ∀ u<n, iterar j u≠iterar i n) := by
  have h := leer lista (by decide)
  simp only [Nat.sub_self,Nat.zero_add,fila,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  refine ⟨by decide +kernel,⟨?_,by decide +kernel,by decide +kernel⟩,?_,
          by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i hi
    have z := h i hi
    exact ⟨z.1.1.1.1,z.1.1.1.2,z.1.1.2⟩
  · intro i hi
    exact (h i (by omega)).1.2.resolve_left (by omega)
  · intro i hi
    induction i with
    | zero =>
      intro j hj u hu e
      rw [iterar] at e
      have := tres (by decide +kernel : n%3=0) e
      omega
    | succ i ih =>
      intro j hj u hu e
      have a := (h i (by omega)).2.resolve_left (by omega)
      have b := (h (i+1) (by omega)).1.1.1.1
      cases j with
      | zero => rw [iterar] at e; omega
      | succ j =>
        have ne := ih (by omega) j (by omega) u hu
        rw [sumar j 1,iterar,iterar,sumar i 1,iterar,iterar] at e
        have z := marcha (iterar j u)
        rw [e] at z
        unfold Paso at z
        simp only [nueva,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at a
        rcases z with ⟨_,v⟩|⟨_,v⟩
        · exact excluye (a.1.resolve_left (by omega)) (j:=j) (by omega) (by omega) hu
        exact excluye (a.2.resolve_left (by omega)) (j:=j) (by omega) (by omega) hu

#print axioms optima
end Franjas.Demora.Ejemplo
