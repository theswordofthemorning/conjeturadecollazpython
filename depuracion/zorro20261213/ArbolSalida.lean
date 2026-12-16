/- Cotas necesarias para la búsqueda inversa. Una hoja por sí sola
   no garantiza una llegada. Se verifica la vuelta por separado. -/
import BaseSalida
namespace ArbolSalida
open Salidas RachaDerecha EntradaDirecta BaseSalida

structure Nodo where
  a : Nat
  b : Nat
  g : Nat
  c : Nat
  deriving DecidableEq, Repr

def Vale (t x : Nat) (p : Nodo) := p.a*t+p.b=p.g*x+p.c

def par (p : Nodo) : Nodo := ⟨2*p.a,2*p.b,p.g,2*p.c⟩
def impar (p : Nodo) : Nodo := ⟨2*p.a,2*p.b,3*p.g,2*p.c+p.g⟩

def Pasa (u r D : Nat) (p : Nodo) :=
  p.b%Nat.gcd p.a p.g=p.c%Nat.gcd p.a p.g ∧
    (2^D*p.a<3^D*p.g*81*u ∨ 2^D*(p.b+p.g)<3^D*p.g*81*r+2^D*p.c)

def Cabe (u r C z e : Nat) (p : Nodo) :=
  p.b%Nat.gcd p.a (p.g*C)=(p.c+p.g*z)%Nat.gcd p.a (p.g*C) ∧
    (p.a<p.g*C*u ∨ p.b+p.g*C*e≤p.c+p.g*(C*r+z))

def Hoja (u r : Nat) (p : Nodo) := Cabe u r 9 2 0 p ∨ Cabe u r 81 20 1 p
instance (u r D p) : Decidable (Pasa u r D p) := by unfold Pasa; infer_instance
instance (u r C z e p) : Decidable (Cabe u r C z e p) := by unfold Cabe; infer_instance
instance (u r p) : Decidable (Hoja u r p) := by unfold Hoja; infer_instance

def buscar (u r i : Nat) (D : Nat) (p : Nodo) : List (Nat × Nodo) :=
  if Pasa u r D p then
    (if Hoja u r p then [(i,p)] else []) ++
    match D with
    | 0 => []
    | d+1 => buscar u r (i+1) d (par p) ++ buscar u r (i+1) d (impar p)
  else []

theorem congruencia {a b g c t l : Nat} (h : a*t+b=g*l+c) :
    b%Nat.gcd a g=c%Nat.gcd a g := by
  have u := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a g) t)
  have v := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right a g) l)
  have z := congrArg (·%Nat.gcd a g) h
  rw [Nat.add_mod,Nat.add_mod (g*l),u,v,Nat.zero_add,Nat.zero_add,Nat.mod_mod,Nat.mod_mod] at z
  exact z

theorem cabe {u r C z e t l : Nat} {p : Nodo} (h : Vale t (C*l+z) p)
    (s : l+e≤u*t+r) : Cabe u r C z e p := by
  unfold Vale at h
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.add_comm _ p.c] at h
  refine ⟨congruencia h,?_⟩
  by_cases a : p.a<p.g*C*u
  · exact Or.inl a
  have v := Nat.mul_le_mul_right t (Nat.le_of_not_lt a)
  have w := Nat.mul_le_mul_left (p.g*C) s
  rw [Nat.mul_add,Nat.mul_add (p.g*C) (u*t),← Nat.mul_assoc (p.g*C)] at w
  rw [Nat.mul_add p.g,← Nat.mul_assoc p.g]
  omega

theorem hoja {u r t A : Nat} {p : Nodo} (h : Vale t A p) (a : Sitio (u*t+r) A) :
    Hoja u r p := by
  rcases a with ⟨l,x,rfl⟩|⟨l,x,rfl⟩
  · exact Or.inl (cabe h (by omega))
  exact Or.inr (cabe h (by omega))

theorem pasa {u r t A n D : Nat} {p : Nodo} (g : 0<u*t+r) (a : Sitio (u*t+r) A)
    (pg : 0<p.g) (b : n≤D) (h : Vale t (iterar n A) p) : Pasa u r D p := by
  unfold Vale at h
  refine ⟨congruencia h,?_⟩
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (D-n)) (cota n A)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel b] at e
  have l := Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_left (tamano g a) (Nat.pow_pos (by decide)))
  have y := Nat.mul_lt_mul_of_pos_left l pg
  rw [Nat.mul_left_comm p.g (2^D),Nat.mul_left_comm p.g (3^D),Nat.mul_add p.g,
    Nat.mul_one,← Nat.mul_assoc (3^D),← Nat.mul_assoc (3^D*p.g),Nat.mul_add (3^D*p.g*81),
    ← Nat.mul_assoc (3^D*p.g*81)] at y
  have z := congrArg (2^D * ·) h
  simp only [Nat.mul_add,← Nat.mul_assoc] at z
  rw [Nat.mul_add (2^D),← Nat.mul_assoc (2^D) p.g] at y
  by_cases f : 2^D*p.a<3^D*p.g*81*u
  · exact Or.inl f
  have := Nat.mul_le_mul_right t (Nat.le_of_not_lt f)
  rw [Nat.mul_add (2^D)]
  omega

theorem paso {x t : Nat} {p : Nodo} (h : Vale t (T x) p) :
    Vale t x (par p) ∨ Vale t x (impar p) := by
  unfold Vale at h
  have l := congrArg (2 * ·) h
  rw [Nat.mul_add,Nat.mul_add 2 (p.g*T x),Nat.mul_left_comm 2 p.g,← Nat.mul_assoc 2 p.a] at l
  by_cases f : x%2=0
  · have z : 2*T x=x := by unfold T; split <;> omega
    rw [z] at l
    exact Or.inl l
  have z : 2*T x=3*x+1 := by unfold T; split <;> omega
  rw [z,Nat.mul_add p.g,Nat.mul_left_comm p.g 3,← Nat.mul_assoc 3 p.g,Nat.mul_one] at l
  right
  unfold Vale impar
  dsimp
  omega

theorem cubre {u r t A : Nat} (g : 0<u*t+r) (a : Sitio (u*t+r) A)
    (D i n : Nat) (p : Nodo) (pg : 0<p.g) (b : n≤D) (h : Vale t (iterar n A) p) :
    ∃ q, (i+n,q) ∈ buscar u r i D p ∧ Vale t A q := by
  induction D generalizing i n p with
  | zero =>
    have e := pasa g a pg b h
    have : n=0 := by omega
    subst n
    have z := hoja (show Vale t A p from h) a
    exact ⟨p,by simp [buscar,e,z],h⟩
  | succ D ih =>
    have e := pasa g a pg b h
    rw [buscar,if_pos e]
    cases n with
    | zero =>
      have z := hoja (show Vale t A p from h) a
      exact ⟨p,List.mem_append_left _ (by simp [z]),h⟩
    | succ n =>
      rw [sumar n 1] at h
      rw [show i+(n+1)=i+1+n by omega]
      rcases paso (x:=iterar n A) h with l|l
      · obtain ⟨q,s,v⟩ := ih (i+1) n (par p) pg (by omega) l
        exact ⟨q,List.mem_append_right _ (List.mem_append_left _ s),v⟩
      obtain ⟨q,s,v⟩ := ih (i+1) n (impar p) (by unfold impar; dsimp; omega) (by omega) l
      exact ⟨q,List.mem_append_right _ (List.mem_append_right _ s),v⟩

#print axioms cubre
end ArbolSalida
