/- El primer sitio llega a un extremo anterior salvo en siete clases.
   En seis de ellas supera el segundo sitio y en la séptima comparte
   un parámetro afín con la otra trayectoria. -/
import CruceAisladas
namespace CribaIzquierda
open Salidas TresUnos RaicesGrafo

def Visita (k H : Nat) := ∃ l i, l<k ∧ i≤H ∧ Lado l (iterar i (9*k+2))

def Seis (k : Nat) := k%64=21 ∨ k%512=303 ∨ k%2048=682 ∨
    k%16384=4247 ∨ k%131072=131070 ∨ k%524288=233015

def Siete (k : Nat) := Seis k ∨ k%64=63

def especial (n r : Nat) :=
    (n==6 && (r==21 || r==63)) || (n==9 && r==303) || (n==11 && r==682) ||
    (n==14 && r==4247) || (n==17 && r==131070) || (n==19 && r==233015)

def pendiente (n r : Nat) := 9*3^(peso n (9*r+2))
def termino (n r : Nat) := iterar n (9*r+2)

theorem trasladado (n r t : Nat) :
    iterar n (9*(r+2^n*t)+2)=termino n r+pendiente n r*t := by
  rw [show 9*(r+2^n*t)+2=9*r+2+2^n*(9*t) from by rw [Nat.mul_left_comm (2^n)]; omega,
    trasladar]
  unfold termino pendiente
  rw [Nat.mul_left_comm, Nat.mul_assoc]

def sirve (m c n r : Nat) :=
    let a := pendiente n r / m
    let b := termino n r / m
    (m*a==pendiente n r && m*b+c==termino n r && a≤2^n &&
      (b<r || (b==0 && r==0 && a<2^n)))

theorem menor {m c n r t : Nat} (s : sirve m c n r=true) (p : 0<r+2^n*t) :
    ∃ l, l<r+2^n*t ∧ iterar n (9*(r+2^n*t)+2)=m*l+c := by
  simp only [sirve,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at s
  obtain ⟨⟨⟨f,g⟩,u⟩,v⟩ := s
  refine ⟨termino n r/m+(pendiente n r/m)*t,?_,?_⟩
  · have j := Nat.mul_le_mul_right t u
    rcases v with v|⟨⟨w,wr⟩,v⟩
    · omega
    by_cases e : t=0
    · subst t; simp at *; omega
    have h := Nat.mul_lt_mul_of_pos_right v (show 0<t by omega)
    omega
  · rw [trasladado,Nat.mul_add,← Nat.mul_assoc,f]
    omega

def hoja (n r : Nat) := especial n r || sirve 9 2 n r || sirve 81 20 n r

def cubre : Nat → Nat → Nat → Bool
  | 0,n,r => hoja n r
  | d+1,n,r => hoja n r || (cubre d (n+1) r && cubre d (n+1) (r+2^n))

theorem excepcion {n r : Nat} (s : especial n r=true) (t : Nat) : Siete (r+2^n*t) := by
  simp only [especial,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at s
  unfold Siete Seis
  rcases s with (((((⟨rfl,h⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
    <;> omega

theorem final {n r t H : Nat} (s : hoja n r=true) (p : 0<r+2^n*t) (g : n≤H) :
    Visita (r+2^n*t) H ∨ Siete (r+2^n*t) := by
  simp only [hoja,Bool.or_eq_true] at s
  rcases s with (e|e)|e
  · exact Or.inr (excepcion e t)
  · obtain ⟨l,u,v⟩ := menor e p
    exact Or.inl ⟨l,n,u,g,Or.inl v⟩
  · obtain ⟨l,u,v⟩ := menor e p
    exact Or.inl ⟨l,n,u,g,Or.inr v⟩

theorem partir {d n r t H : Nat} (s : cubre d n r=true) (p : 0<r+2^n*t) (g : n+d≤H) :
    Visita (r+2^n*t) H ∨ Siete (r+2^n*t) := by
  induction d generalizing n r t with
  | zero => exact final s p g
  | succ d ih =>
    simp only [cubre,Bool.or_eq_true,Bool.and_eq_true] at s
    rcases s with e|⟨e,f⟩
    · exact final e p (by omega)
    have q : 2^n*t=2^(n+1)*(t/2)+2^n*(t%2) := by
      rw [Nat.pow_succ,Nat.mul_assoc,← Nat.mul_add,Nat.div_add_mod]
    rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;> rw [h] at q
    · rw [q,Nat.mul_zero,Nat.add_zero] at p ⊢
      exact ih e p (by omega)
    · rw [show r+2^n*t=r+2^n+2^(n+1)*(t/2) by rw [Nat.mul_one] at q; omega] at p ⊢
      exact ih f p (by omega)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem tabla : cubre 20 0 0=true := by decide +kernel

theorem criba {k H : Nat} (p : 0<k) (q : 20≤H) : Visita k H ∨ Siete k := by
  simpa using partir (t:=k) (H:=H) tabla (by simpa using p) q

theorem sinContacto {k H : Nat} (p : 0<k) (q : 20≤H)
    (s : ¬Contacto H k (9*k+2)) : Siete k := by
  rcases criba p q with ⟨l,i,u,v,g⟩|e
  · exact False.elim (s ⟨l,_,i,0,u,g,v,Nat.zero_le H,rfl⟩)
  exact e

#print axioms tabla
#print axioms criba
#print axioms sinContacto
end CribaIzquierda
