/- Una rama que no activa la señal en el paso siguiente admite
   prolongaciones con una racha impar arbitrariamente larga. -/
import ClasePeso
namespace ContinuidadPeso
open Salidas TresUnos EntradaDirecta ClasePeso FiltroPeso ContinuarFiltroTres

def valor (a j : Nat) := iterar j (z a)
def Listo (a j : Nat) := ¬Hay a j ∧ valor a j%3≠1
def Dos (a j : Nat) := Hay a (j+1) ∧ Hay (a+2^j) (j+1)

theorem cambio (a j : Nat) :
    valor (a+2^j) j=valor a j+3^(peso j (z a))*531441 := by
  have e : z (a+2^j)=z a+2^j*531441 := by
    unfold z
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_comm 531441 (2^j)]
  unfold valor
  rw [e,trasladar]

theorem respeta (a j : Nat) :
    (Hay (a+2^j) j ↔ Hay a j) ∧
    (valor (a+2^j) j%3=valor a j%3) ∧
    peso j (z (a+2^j))=peso j (z a) := by
  have d : z (a+2^j)=z a+2^j*531441 := by
    unfold z
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_comm 531441 (2^j)]
  have e := comparte (a:=a) (J:=j) 1
  rw [Nat.mul_one] at e
  rw [cambio,d,pesoTrasladado]
  exact ⟨e,by omega,rfl⟩

theorem impar (a j : Nat) : ∃ b, (b=a ∨ b=a+2^j) ∧ valor b j%2=1 := by
  by_cases r : valor a j%2=1
  · exact ⟨a,Or.inl rfl,r⟩
  refine ⟨a+2^j,Or.inr rfl,?_⟩
  rw [cambio]
  have e : 3^peso j (z a)%2=1 := by rw [Nat.pow_mod]; simp
  omega

theorem sucesor (a j : Nat) :
    valor a (j+1)=T (valor a j) ∧
    peso (j+1) (z a)=peso j (z a)+valor a j%2 := by
  unfold valor
  rw [sumarPeso,sumar]
  exact ⟨rfl,by simp [peso]⟩

theorem libre {a j : Nat} (r : Listo a j) (p : valor a j%2=1) : Listo a (j+1) := by
  obtain ⟨e,t⟩ := sucesor a j
  have m := r.2
  have h : valor a (j+1)%9≠2 ∧ valor a (j+1)%3=2 := by
    rw [e]
    unfold T; split <;> omega
  refine ⟨?_,by omega⟩
  rintro ⟨i,l,c⟩
  by_cases b : i≤j
  · exact r.1 ⟨i,b,c⟩
  rw [show i=j+1 by omega] at c
  have g : 2^(15+j)≤2*3^(10+peso j (z a)) := by
    apply Nat.le_of_not_lt
    intro u
    exact r.1 ⟨j,Nat.le_refl _,Or.inl u⟩
  unfold Comun at c
  rw [modular] at c
  change Prueba _ _ (valor a (j+1)) at c
  rw [t,p,← Nat.add_assoc 10,← Nat.add_assoc 15] at c
  unfold Prueba at c
  rw [Nat.pow_succ',Nat.pow_succ'] at c
  omega

theorem seguir {a j : Nat} (r : Listo a j) :
    ∃ b, (b=a ∨ b=a+2^j) ∧ Listo b (j+1) ∧
      peso (j+1) (z b)=peso j (z a)+1 := by
  obtain ⟨b,e,p⟩ := impar a j
  have w : Listo b j ∧ peso j (z b)=peso j (z a) := by
    rcases e with rfl|rfl
    · exact ⟨r,rfl⟩
    obtain ⟨m,n,t⟩ := respeta a j
    exact ⟨⟨fun u => r.1 (m.mp u),by rw [n]; exact r.2⟩,t⟩
  exact ⟨b,e,libre w.1 p,by rw [(sucesor b j).2,p,w.2]⟩

theorem primero {a j : Nat} (r : ¬Dos a j) :
    ∃ b, (b=a ∨ b=a+2^j) ∧ Listo b (j+1) := by
  have w : ∃ b, (b=a ∨ b=a+2^j) ∧ ¬Hay b (j+1) := by
    by_cases s : Hay a (j+1)
    · exact ⟨a+2^j,Or.inr rfl,fun t => r ⟨s,t⟩⟩
    exact ⟨a,Or.inl rfl,s⟩
  obtain ⟨b,e,n⟩ := w
  by_cases h : valor b j%3=1
  · refine ⟨b,e,n,?_⟩
    rw [(sucesor b j).1]
    unfold T; split <;> omega
  have q : ¬Hay b j := by
    rintro ⟨i,l,m⟩
    exact n ⟨i,by omega,m⟩
  have y : Listo a j := by
    rcases e with rfl|rfl
    · exact ⟨q,h⟩
    obtain ⟨m,u,_⟩ := respeta a j
    rw [u] at h
    exact ⟨fun t => q (m.mpr t),h⟩
  obtain ⟨v,s,t,_⟩ := seguir y
  exact ⟨v,s,t⟩

theorem prolongar {a j : Nat} (r : ¬Dos a j) (n : Nat) :
    ∃ t, t<2^(1+n) ∧ Listo (a+2^j*t) (j+1+n) ∧ n≤peso (j+1+n) (z (a+2^j*t)) := by
  induction n with
  | zero =>
    obtain ⟨b,e,p⟩ := primero r
    rcases e with rfl|rfl
    · exact ⟨0,by decide,by simpa using p,by omega⟩
    exact ⟨1,by decide,by simpa using p,by omega⟩
  | succ n ih =>
    obtain ⟨t,h,p,q⟩ := ih
    obtain ⟨b,e,m,w⟩ := seguir p
    rw [← Nat.add_assoc 1 n 1,← Nat.add_assoc (j+1) n 1,Nat.pow_succ']
    rcases e with rfl|rfl
    · exact ⟨t,by omega,m,by omega⟩
    rw [Nat.add_assoc j 1 n,Nat.pow_add 2 j (1+n),Nat.add_assoc a,← Nat.mul_add] at m w
    exact ⟨t+2^(1+n),by omega,by rw [Nat.add_assoc j 1 n]; exact m,by
      rw [Nat.add_assoc j 1 n] at q ⊢; omega⟩

#print axioms cambio
#print axioms respeta
#print axioms impar
#print axioms sucesor
#print axioms libre
#print axioms seguir
#print axioms primero
#print axioms prolongar
end ContinuidadPeso
