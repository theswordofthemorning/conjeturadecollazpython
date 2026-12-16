/- Los primeros regresos de l distinto de dos módulo cuatro
   enumeran cada destino una sola vez. -/
import RetornoElegido
namespace BiyeccionRetorno
open Salidas TerminalesHuella FuenteTerminal IndiceTerminal RelojFuente RetornoElegido

def Par (l n : Nat) := ∃ s, Indice s l ∧ Fuente n s

variable {l j m k n r : Nat}

theorem origen (n : Nat) : ∃ l, Par l n := by
  obtain ⟨s,f⟩ := hay (a:=16*n+11) (by omega)
  have g := (FuenteTerminal.valor (n:=n) f).2
  obtain ⟨l,p⟩ := IndiceTerminal.existe (by omega) f.2
  exact ⟨l,s,p,f⟩

theorem entrada (p : Par l n) : Clases l := by
  obtain ⟨s,q,f⟩ := p
  have := (FuenteTerminal.valor f).2
  exact (dominio _).mp ⟨s,by omega,q⟩

theorem destino (p : Clases l) : ∃ n, Par l n := by
  obtain ⟨s,g,q⟩ := (dominio _).mpr p
  obtain ⟨n,f⟩ := corresponde q.1 q.2.1 (by omega)
  exact ⟨n,s,q,f⟩

theorem inyectiva (p : Par l n) (q : Par k n) : l=k := by
  obtain ⟨s,u,v⟩ := p
  obtain ⟨t,b,c⟩ := q
  rw [unica v c] at u
  exact indiceUnico u b

theorem regreso (p : Par l n) : ∃ t, Primero l (3*n+2) t := by
  obtain ⟨s,q,f⟩ := p
  obtain ⟨d,w⟩ := reloj f
  rcases fechas q w with ⟨_,a⟩|⟨_,a⟩ <;> exact ⟨_,a⟩

def Vuelta (l j : Nat) := l%4≠2 ∧ ∃ t, Primero l j t

theorem ramas : Vuelta l j ↔
    (l=4*(j/3) ∧ j%3=0) ∨ (l=8*(j/3)+3 ∧ j%3=1) ∨
    (Par l (j/3) ∧ j%3=2) := by
  have a (m : Nat) : Primero (4*m) (3*m) 2 :=
    primero (r:=0) ⟨36*m+3,by omega,by omega,by omega⟩
  have b (m : Nat) : Primero (8*m+3) (3*m+1) 3 :=
    primero (r:=1) ⟨36*m+15,by omega,by omega,by omega⟩
  constructor
  · rintro ⟨e,t,h⟩
    by_cases v : l%4=0
    · have z := a (l/4)
      rw [show 4*(l/4)=l by omega] at z
      have := (univoco h z).2
      omega
    by_cases w : l%8=3
    · have z := b (l/8)
      rw [show 8*(l/8)+3=l by omega] at z
      have := (univoco h z).2
      omega
    obtain ⟨n,f⟩ := destino (l:=l) (by unfold Clases;omega)
    obtain ⟨i,r⟩ := regreso f
    have := (univoco h r).2
    exact Or.inr (Or.inr ⟨by rw [show j/3=n by omega];exact f,by omega⟩)
  rintro (⟨e,h⟩|⟨e,h⟩|⟨p,h⟩)
  · have z := a (j/3)
    rw [←e,show 3*(j/3)=j by omega] at z
    exact ⟨by omega,2,z⟩
  · have z := b (j/3)
    rw [←e,show 3*(j/3)+1=j by omega] at z
    exact ⟨by omega,3,z⟩
  have z := regreso p
  rw [show 3*(j/3)+2=j by omega] at z
  have w := entrada p
  unfold Clases at w
  exact ⟨by omega,z⟩

theorem total (p : l%4≠2) : ∃ j, Vuelta l j := by
  by_cases g : l%4=0
  · exact ⟨3*(l/4),ramas.mpr (by omega)⟩
  by_cases u : l%8=3
  · exact ⟨3*(l/8)+1,ramas.mpr (by omega)⟩
  obtain ⟨n,f⟩ := destino (l:=l) (by unfold Clases;omega)
  exact ⟨_,p,regreso f⟩

theorem unico (p : Vuelta l j) (q : Vuelta l m) : j=m := by
  obtain ⟨_,_,a⟩ := p
  obtain ⟨_,_,b⟩ := q
  exact (univoco a b).2

theorem cobertura (j : Nat) : ∃ l, Vuelta l j := by
  obtain ⟨l,p⟩ := origen (j/3)
  by_cases h : j%3=0
  · exact ⟨4*(j/3),ramas.mpr (by omega)⟩
  by_cases g : j%3=1
  · exact ⟨8*(j/3)+3,ramas.mpr (by omega)⟩
  exact ⟨l,ramas.mpr (Or.inr (Or.inr ⟨p,by omega⟩))⟩

theorem antecedente (p : Vuelta l j) (q : Vuelta k j) : l=k := by
  rcases ramas.mp p with a|a|a <;> rcases ramas.mp q with b|b|b <;> try omega
  exact inyectiva a.1 b.1

theorem derecha : Vuelta l (9*m+2) ↔ Par l (3*m) := by
  rw [ramas,show (9*m+2)/3=3*m by omega]
  constructor
  · rintro (a|a|a)
    · omega
    · omega
    exact a.1
  exact fun a => Or.inr (Or.inr ⟨a,by omega⟩)

#print axioms regreso
#print axioms ramas
#print axioms total
#print axioms unico
#print axioms cobertura
#print axioms antecedente
#print axioms derecha
end BiyeccionRetorno
