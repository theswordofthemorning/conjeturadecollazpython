/- Formas de entrada cuatro pasos después de la racha impar. -/
import InduccionTercero
namespace CuartoRacha
open Salidas RachaDerecha DosTrasRacha PredecesorSalida

def Entrada (k A s j : Nat) := Sitio k A ∧
    iterar j A=iterar (s+4) (81*k+20) ∧
    (0<j → iterar (j-1) A≠iterar (s+3) (81*k+20))

def Escala (F G : Nat) := (F%4=1 ∧ G=F) ∨ (F%4=3 ∧ G=3*F)

theorem valor {k s F : Nat} (e : Rama k s F) :
    ∃ G, Escala F G ∧ 4*iterar (s+2) (81*k+20)+1=G ∧ G%3=0 := by
  have := (final e).2.2.2
  rcases umbral e with ⟨h,a⟩|⟨h,a⟩
  · exact ⟨F,Or.inl ⟨h,rfl⟩,a,this⟩
  exact ⟨3*F,Or.inr ⟨h,rfl⟩,a,by omega⟩

theorem unico {F G B : Nat} (g : Escala F G) (b : Escala F B) : G=B := by
  unfold Escala at g b
  omega

theorem cero {k s F G : Nat} (e : Rama k s F) (a : Escala F G) (h : G%9≠0) :
    s=0 ∧ G=F ∧ F=81*k+21 := by
  have y := (final e).2.2.2
  have t := segundo e
  unfold Escala at a
  have u : G=F := by omega
  have v : s=0 := by
    by_cases l : 0<s
    · have := t l; omega
    omega
  obtain ⟨b,r,_,w⟩ := e
  subst s
  exact ⟨rfl,u,by omega⟩

theorem casos {z G : Nat} (h : 4*z+1=G) (r : G%3=0) :
    (G%16=1 ∧ 8*T z+1=G ∧ 16*T (T z)+1=G) ∨
    (G%16=5 ∧ T (T z)%3=1) ∨
    (G%16=9 ∧ 8*T z+1=G ∧ 16*T (T z)=3*G+5) ∨
    (G%16=13 ∧ 8*T z=3*G+1 ∧ 16*T (T z)=9*G+11) := by
  have v : G%16=1 ∨ G%16=5 ∨ G%16=9 ∨ G%16=13 := by omega
  rcases v with y|y|y|y
  · left; refine ⟨y,?_⟩
    unfold T; split <;> split <;> omega
  · right; left; refine ⟨y,?_⟩
    unfold T; split <;> split <;> omega
  · right; right; left; refine ⟨y,?_⟩
    unfold T; split <;> split <;> omega
  right; right; right; refine ⟨y,?_⟩
  unfold T; split <;> split <;> omega

theorem dos_pasos {k s G : Nat} (h : 4*iterar (s+2) (81*k+20)+1=G) (r : G%3=0) :
    (G%16=1 ∧ 8*iterar (s+3) (81*k+20)+1=G ∧ 16*iterar (s+4) (81*k+20)+1=G) ∨
    (G%16=5 ∧ iterar (s+4) (81*k+20)%3=1) ∨
    (G%16=9 ∧ 8*iterar (s+3) (81*k+20)+1=G ∧ 16*iterar (s+4) (81*k+20)=3*G+5) ∨
    (G%16=13 ∧ 8*iterar (s+3) (81*k+20)=3*G+1 ∧ 16*iterar (s+4) (81*k+20)=9*G+11) := by
  rw [show s+4=s+3+1 by omega,sumar (s+3) 1,show s+3=s+2+1 by omega,sumar (s+2) 1]
  exact casos h r

theorem inicio {k A s F G : Nat} (e : Rama k s F) (a : Escala F G)
    (w : Sitio k A) : 16*A≠3*G+5 := by
  intro p
  obtain ⟨v,t,o,rfl⟩ := e
  have u := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) s)
  have m := tres t
  unfold Escala at a
  rcases w with ⟨l,b,rfl⟩|⟨l,b,rfl⟩
  · omega
  cases s with
  | zero => omega
  | succ s =>
    rw [Nat.pow_succ',Nat.mul_assoc] at t
    rw [Nat.pow_succ',Nat.mul_assoc] at a
    cases s with
    | zero => omega
    | succ s =>
      obtain ⟨i,rfl⟩ := Nat.dvd_of_mod_eq_zero m
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (3^s) 3] at a
      omega

theorem positivo {k A s F j : Nat} (e : Rama k s F) (p : Entrada k A s j) : 0<j := by
  cases j with
  | succ j => omega
  | zero =>
    obtain ⟨G,b,u,r⟩ := valor e
    obtain ⟨a,z,_⟩ := p
    change A=iterar (s+4) (81*k+20) at z
    have m := sitio a
    have h := dos_pasos u r
    rw [← z] at h
    rcases h with ⟨_,_,x⟩|⟨_,x⟩|⟨_,_,x⟩|⟨_,_,x⟩
    · have y := cero e b (by omega)
      omega
    · omega
    · exact False.elim (inicio e b a x)
    omega

theorem primera {k A s F G j : Nat} (e : Rama k s F) (a : Escala F G)
    (p : Entrada k A s j) :
    ∃ n, j=n+1 ∧
    ((G%16=1 ∧ 24*iterar n A+9=G) ∨
     (G%16=9 ∧ 8*iterar n A=3*G+5) ∨ (G%16=13 ∧ 8*iterar n A=9*G+11)) := by
  have h := positivo e p
  obtain ⟨B,b,u,r⟩ := valor e
  rw [← unico a b] at u r
  have f := dos_pasos u r
  cases j with
  | zero => omega
  | succ n =>
    obtain ⟨_,y,l⟩ := p
    have t : iterar n A≠iterar (s+3) (81*k+20) := l h
    rw [show s+4=s+3+1 by omega,sumar (s+3) 1] at y f
    rw [sumar n 1] at y
    change T (iterar n A)=T (iterar (s+3) (81*k+20)) at y
    refine ⟨n,rfl,?_⟩
    rcases f with ⟨m,o,v⟩|⟨m,o⟩|⟨m,o,v⟩|⟨m,o,v⟩
    · left; exact ⟨m,by unfold T at y; split at y <;> split at y <;> omega⟩
    · change T (iterar (s+3) (81*k+20))%3=1 at o
      unfold T at y o; split at y <;> split at y <;> split at o <;> omega
    · right; left; exact ⟨m,by unfold T at y; split at y <;> split at y <;> omega⟩
    · right; right; exact ⟨m,by unfold T at y; split at y <;> split at y <;> omega⟩

#print axioms positivo
#print axioms primera
end CuartoRacha
